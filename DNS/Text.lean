import DNS.Basic

/-!
# Names written as text

This file is ours. It reads a name from its printed form, so that the examples of the documents can be written with
the names that they have there. The documents themselves are transcribed without the printed form (RFC 1034, 3.1).
-/
namespace DNS

/-- The labels in a printed name such as `"www.example."`: the octets between the dots. There are no escapes. -/
def labelsOfText (text : String) : List (List UInt8) :=
  (text.toUTF8.data.toList.splitOn 0x2E).filter (· ≠ [])

/-- The name that is printed as `text`. That its labels and their sum are not too long is checked when it is read. -/
def name (text : String)
    (each : ∀ octets ∈ labelsOfText text, 0 < octets.length ∧ octets.length ≤ 63 := by decide +kernel)
    (sum : ((labelsOfText text).map (·.length + 1)).sum + 1 ≤ 255 := by decide +kernel) : Name where
  labels := (labelsOfText text).attach.map fun octets => ⟨octets.1, (each _ octets.2).1, (each _ octets.2).2⟩
  length_le := by simpa [Function.comp_def] using sum

example : name "." = Name.root := by decide +kernel
example : (name "a.EDU.").labels.map (·.octets) = [[0x61], [0x45, 0x44, 0x55]] := by decide +kernel

end DNS

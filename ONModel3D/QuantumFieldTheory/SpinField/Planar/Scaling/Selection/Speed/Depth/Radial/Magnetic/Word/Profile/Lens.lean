module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Basic

/-! One observed leg and its two-valued raw mark generate a
linear record on the full input table. The comparison at another
base uses the very same reports and sign probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset WordJet PowerSeries
open Reference (Letters)
open Meet.Mixing (mean)
open scoped Classical

namespace Panel
variable {A X σ Y : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype Y]
    {T : Panel A} {i : T.I}
    (U : ℤ → Reference.Expansion σ A X) (s : σ) (n : ℤ)
    (p : Letters A) (x : X)

local notation "G" => Profile.test U s n
local notation "P" => mean p (sites T)

structure Lens (T : Panel A) (i : T.I) (Y : Type) where
  key : T.Ω → Y
  point : Y → T.Ω
  joint : Y → Bool → T.Test
  pair : Bool → T.Test
  mark : Bool → ℝ
  product : Bool → ℝ
  located : ∀ o, T.marginal o i = T.marginal (point (key o)) i
  marked : ∀ o, T.marked o i = T.marked (point (key o)) i
  fiber : ∀ y z, ∑ o ∈ T.atoms with key o = y, T.joint o z = T.marginal (point y) i z
  mass : ∀ y z, ∑ b, joint y b z = T.marginal (point y) i z
  signal : ∀ y z, ∑ b, mark b * joint y b z = T.marked (point y) i z
  reference : ∀ z, ∑ b, product b * pair b z = T.pair i z

variable {S : Finset Site}

omit [MeasurableSpace A] in
theorem test_sum {Ω : Type} (a : Finset Ω) (f : Ω → (↥S → A) → ℝ) :
    ∑ o ∈ a, G (f o) x = G (fun z => ∑ o ∈ a, f o z) x := by
  simp only [Profile.test,map_sum,sum_mul]
  rw [sum_comm]

def probe (f : Bool → (↥S → A) → ℝ) (b : Bool → ℝ) : WordJet.Reading where
  Ω := Bool
  atoms := univ
  p j := mean p S (f j)
  q j := G (f j) x
  mark := b

theorem probe_mass (f : Bool → (↥S → A) → ℝ) (b : Bool → ℝ) :
    (probe U s n p x f b).mass = mean p S (fun z => ∑ j, f j z) := by
  simp only [probe,WordJet.Reading.mass,mean,mul_sum]
  rw [sum_comm]

theorem probe_density (f : Bool → (↥S → A) → ℝ) (b : Bool → ℝ) :
    (probe U s n p x f b).density = G (fun z => ∑ j, f j z) x :=
  test_sum U s n x _ _

theorem probe_numerator (f : Bool → (↥S → A) → ℝ) (b : Bool → ℝ) (r : ℝ) :
    (probe U s n p x f (fun j => r * b j)).numerator =
      r * mean p S (fun z => ∑ j, b j * f j z) := by
  simp only [probe,WordJet.Reading.numerator,mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun j _ => by ac_rfl

theorem probe_marked (f : Bool → (↥S → A) → ℝ) (b : Bool → ℝ) (r : ℝ) :
    (probe U s n p x f (fun j => r * b j)).marked =
      C r * G (fun z => ∑ j, b j * f j z) x := by
  simp only [probe,WordJet.Reading.marked,Profile.test,mul_sum,map_sum,sum_mul,map_mul]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun j _ => by ac_rfl

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end

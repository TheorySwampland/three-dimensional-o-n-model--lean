module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Channel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read a finite jet at an arbitrary radius while reserving a larger disk for the omitted degrees. All powers are measured in the original direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open scoped Classical Topology

variable {A I : Type} {k j : ℕ} {r R t E B H M δ η : ℝ} {u v : Direction}

def value (k : ℕ) (t : ℝ) (f : Direction) := WordJet.read k (PowerSeries.rescale t f)

theorem norm (k : ℕ) (R t : ℝ) (f : Direction) :
    testNorm k R (PowerSeries.rescale t f) = testNorm k (t*R) f := by
  simp only [testNorm,radius_eq,realNorm_eq,coeff_rescale,abs_mul,abs_pow,mul_pow]
  exact sum_congr rfl fun _ _ => by ring

theorem bound (hR : 1 ≤ R) (k : ℕ) (t : ℝ) (f : Direction) :
    |value k t f| ≤ testNorm k (t*R) f := by
  rw [← norm]
  exact read_le_radius realNorm k hR _

theorem product (hR : 1 ≤ R) (k : ℕ) (t : ℝ) (f g : Direction) :
    |value k t f * value k t g - value k t (f*g)| ≤
      (R⁻¹)^(k+1)*(testNorm k (t*R) f * testNorm k (t*R) g) := by
  rw [← norm,← norm,value,value,value,map_mul]
  exact read_mul_error realNorm k hR _ _

theorem scalar (k : ℕ) (t x : ℝ) (f : Direction) :
    value k t (C x*f) = x*value k t f := by
  simp only [value,WordJet.read,coeff_rescale,coeff_C_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem sub (k : ℕ) (t : ℝ) (f g : Direction) :
    value k t (f-g) = value k t f - value k t g := by
  rw [value,map_sub,read_sub]; rfl

theorem sum {I : Type} (k : ℕ) (t : ℝ) (s : Finset I) (f : I → Direction) :
    value k t (∑ i ∈ s, f i) = ∑ i ∈ s, value k t (f i) := by
  simp only [value,WordJet.read,map_sum]
  rw [sum_comm]

theorem one (k : ℕ) (t : ℝ) : value k t 1 = 1 := by rw [value,map_one,read_one]

theorem const (k : ℕ) (t x : ℝ) : value k t (C x) = x := by
  simpa only [mul_one,one] using scalar k t x 1

theorem shifted {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : X → Direction} (h : Arm.Graded p) (k : ℕ) (t : ℝ) (x : X) :
    value k t (p x) = WordJet.read k (p (t • x)) := by
  rw [value,WordJet.read,WordJet.read]
  refine sum_congr rfl ?_
  intro i _
  obtain ⟨f,hf⟩ := h i
  rw [coeff_rescale,← hf,← hf,f.map_smul_univ (fun _ => t) (fun _ => x)]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read
end

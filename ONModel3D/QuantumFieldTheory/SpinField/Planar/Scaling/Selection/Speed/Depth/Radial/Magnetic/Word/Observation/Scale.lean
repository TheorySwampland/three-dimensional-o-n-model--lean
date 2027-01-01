module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch.Tail

/-! Dilate all coefficients by the actual displacement before taking the finite Taylor polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k : ℕ} {x : X}
    {p q : Letters A} {M ε : ℝ}
open Magnetic.Word.Toll (evaluate)
open Meet.Reading (project)
variable {α : ℝ} {d : ℕ} {f g : X → Direction}

theorem homogeneous (hf : Arm.Graded f) (α : ℝ) (x : X) (n : ℕ) :
    coeff n (f (α • x)) = α^n * coeff n (f x) := by
  obtain ⟨D,hD⟩ := hf n
  rw [← hD,← hD]
  simpa only [prod_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    D.map_smul_univ (fun _ => α) (fun _ => x)

theorem radius_scale (hf : Arm.Graded f) (α r : ℝ) (x : X) (k : ℕ) :
    testNorm k r (f (α • x)) = testNorm k (α*r) (f x) := by
  simp only [testNorm,radius_eq,realNorm_eq,homogeneous hf,abs_mul,abs_pow,mul_pow]
  exact sum_congr rfl fun _ _ => by ring

theorem read_scaled (hf : Arm.Graded f) (ha : 0 < α) (hu : α ≤ 1) (x : X) (k : ℕ) :
    |WordJet.read k (f (α • x))| ≤ testNorm k 1 (f x) := by
  have hh := read_le_radius realNorm k ((one_le_inv₀ ha).mpr hu) (f (α • x))
  rw [realNorm_eq,radius_scale hf,mul_inv_cancel₀ ha.ne'] at hh
  exact hh

theorem read_near (hf : Arm.Graded f) (ha : 0 < α) (hu : α ≤ 1)
    (hz : coeff 0 (f x) = 1) (k : ℕ) :
    |WordJet.read k (f (α • x))-1| ≤ α*testNorm k 1 (f x) := by
  have hh := read_le_radius realNorm k (r := 1) le_rfl (f (α • x)-1)
  rw [realNorm_eq,WordJet.read_sub,WordJet.read_one] at hh
  have he := radius_scale (hf.sub Arm.Graded.one) α 1 x k
  rw [mul_one] at he
  have h := test_positive ha.le hu k (f x)
  rw [hz,map_one] at h
  exact hh.trans (he.trans_le h)

theorem scaled_product (hf : Arm.Graded f) (hg : Arm.Graded g) (ha : 0 < α)
    (hu : α ≤ 1) (x : X) (k : ℕ) :
    |WordJet.read k (f (α • x))*WordJet.read k (g (α • x)) -
      WordJet.read k (f (α • x)*g (α • x))| ≤
      α^(k+1) * (testNorm k 1 (f x) * testNorm k 1 (g x)) := by
  have hh := read_mul_error realNorm k ((one_le_inv₀ ha).mpr hu)
    (f (α • x)) (g (α • x))
  rw [realNorm_eq,inv_inv,radius_scale hf,radius_scale hg,mul_inv_cancel₀ ha.ne'] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation
end

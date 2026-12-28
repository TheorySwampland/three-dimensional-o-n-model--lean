module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Pairing

/-! Summing a signed single-leg cutoff before taking any absolute
value. The full product is retained, including tuples with collisions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory
open Selection.Observation.Estimate renaming weight → samplingWeight

variable {n : ℕ} (B : Finset Site) (W : Fin n → Site → ℝ)

def mass (x : Fin n → Site) := ∏ i, W i (x i)

def smear (F : (Fin n → Site) → ℝ) :=
  ∑ z : Fin n → ↥B, mass W (tupleEmbedding n B z) * F (tupleEmbedding n B z)

def Supported : Prop := ∀ i x, x ∉ B → W i x = 0

def mask (r : Fin n) (g : Site → ℝ) : Fin n → Site → ℝ :=
  Function.update W r (fun x => W r x * g x)

theorem mass_mask (r : Fin n) (g : Site → ℝ) (x : Fin n → Site) :
    mass (mask W r g) x = mass W x * g (x r) := by
  unfold mass
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r)]
  have he : ∏ j ∈ Finset.univ.erase r, mask W r g j (x j) =
      ∏ j ∈ Finset.univ.erase r, W j (x j) :=
    Finset.prod_congr rfl fun j hj => by rw [mask, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he, mask, Function.update_self, ← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ r)]

theorem smear_mask (r : Fin n) (g : Site → ℝ) (F : (Fin n → Site) → ℝ) :
    smear B W (fun x => g (x r) * F x) = smear B (mask W r g) F := by
  simp only [smear, mass_mask, mul_assoc]

theorem smear_sub (F G : (Fin n → Site) → ℝ) :
    smear B W (fun x => F x - G x) = smear B W F - smear B W G := by
  simp only [smear, mul_sub, Finset.sum_sub_distrib]

theorem smear_add (F G : (Fin n → Site) → ℝ) :
    smear B W (fun x => F x + G x) = smear B W F + smear B W G := by
  simp only [smear, mul_add, Finset.sum_add_distrib]

theorem smear_sum {ι : Type*} (s : Finset ι) (F : ι → (Fin n → Site) → ℝ) :
    smear B W (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, smear B W (F i) := by
  simp only [smear, Finset.mul_sum]
  rw [Finset.sum_comm]

variable {B W}

theorem Supported.full (h : Supported B W) (F : (Fin n → Site) → ℝ) :
    ∑' x, mass W x * F x = smear B W F := by
  rw [tsum_eq_sum (s := Finset.univ.map (tupleEmbedding n B)), Finset.sum_map]
  · rfl
  intro x hx
  have he : ¬∀ i, x i ∈ B := fun ha =>
    hx (Finset.mem_map.mpr ⟨fun i => ⟨x i, ha i⟩, Finset.mem_univ _, rfl⟩)
  obtain ⟨i, hi⟩ := not_forall.mp he
  rw [mass, Finset.prod_eq_zero (Finset.mem_univ i) (h i (x i) hi), zero_mul]

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) (f : Fin n → RealTest)

def samples (i : Fin n) (x : Site) := sampleCoeff ν a (f i) x

theorem weighted (h : Supported B (samples ν a f)) (r : Fin n) (g : Site → ℝ)
    (F : (Fin n → Site) → ℝ) :
    ∑' x, samplingWeight ν a f x * (g (x r) * F x) =
      smear B (mask (samples ν a f) r g) F :=
  (h.full _).trans (smear_mask B _ r g F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end

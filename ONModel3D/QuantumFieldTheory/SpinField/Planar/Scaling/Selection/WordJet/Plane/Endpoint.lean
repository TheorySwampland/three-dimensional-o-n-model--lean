module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Pencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread

/-! Recovery of homogeneous terms on the entire sparse record, with
arbitrary common postprocessing. The target order may be specified
before the source cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane

open Finset Filter PowerSeries
open Meet.Sparse

variable {ι J K E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {a : ι → ℝ} {H : ι → History}
    {z : ∀ s, Trace (H s)} {v : ∀ s, Fixed.Axis (turn (H s))}
    {B k : ℕ} {d : ℕ → J → ι → ℝ} {r : ℕ → K → ι → ℝ}

theorem translated {f : Form} {p : FormalMultilinearSeries ℝ E ℝ} {x y : E} {a : ℝ}
    (ha : 0 < a) (m j : ℕ) (hf : ∀ i ∈ range (m+1), coeff i f = coeff i (pencil p x y)) :
    coeff j (read m (pack a f)) =
      (p.changeOriginSeries j).partialSum (m+1-j) (a • x) (fun _ => y) := by
  rw [← along_read, ← pencil_pack _ _ _ ha]
  apply congrArg (coeff j)
  refine sum_congr rfl fun i hi => ?_
  simp only [pack, RingHom.comp_apply, coeff_rescale, coeff_map, hf i hi]

/-- The full signed comparison after the same kernel on both sides.
The polynomial at the initial point is identified degree by degree,
so these identities need not hold eventually for all degrees at once. -/
theorem Inputs.transfer (h : Inputs l a H z v B k d r) (ha : Meet.PositiveScale l a)
    (hs : ∀ A : ℕ, ∀ᶠ s in l, (H s).Screen (a s ^ (1-1/4:ℝ)) (a s^A))
    (hf : ∀ A : ℕ, ∀ᶠ s in l, (H s).Shield (a s ^ A))
    (p q : ∀ s, (H s).law.Ω → FormalMultilinearSeries ℝ E ℝ) (x y : ι → E)
    (hp : ∀ i : ℕ, ∀ᶠ s in l, ∀ t ∈ (H s).law.atoms,
      coeff i ((z s).full t (H s).length) = coeff i (pencil (p s t) (x s) (y s)))
    (hq : ∀ j ≤ k, ∀ᶠ s in l, ∀ t ∈ (H s).law.atoms,
      coeff j ((v s).full t (H s).length) = q s t j (fun _ => y s)) (A : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ s in l, ∀ j ≤ k, ∀ (Y : Type) (T : Finset Y)
      (R : (H s).law.Ω → Y → ℝ),
      (∀ t ∈ (H s).law.atoms, ∀ w ∈ T, 0 ≤ R t w) →
      (∀ t ∈ (H s).law.atoms, ∑ w ∈ T, R t w ≤ 1) →
      Meet.Sparse.variation T
        (fun w => ∑ t ∈ (H s).law.atoms, (H s).law.p t * q s t j (fun _ => y s) * R t w)
        (fun w => ∑ t ∈ (H s).law.atoms, (H s).law.q t *
          (((p s t).changeOriginSeries j).partialSum (m+1-j) (a s • x s) (fun _ => y s)) * R t w)
          ≤ a s ^ A := by
  have hm := (h.source 0).2.mass.mono fun _ h => h.2
  filter_upwards [(h.reports ha).postprocess ha hm hs hf A] with m ht
  have h₀ := (eventually_all_finset (range (m+1))).mpr fun i _ => hp i
  have h₁ := (eventually_all_finset (range (k+1))).mpr fun j hj => hq j (mem_range_succ_iff.mp hj)
  filter_upwards [ha.pos, ht, h₀, h₁] with s he hu h₀ h₁ j hj Y T R hr hr'
  refine le_trans (le_of_eq ?_) (hu j hj Y T R hr hr')
  apply congrArg₂ (Meet.Sparse.variation T)
  · funext w
    refine sum_congr rfl fun t ht => ?_
    rw [← h₁ j (mem_range_succ_iff.mpr hj) t ht]
    rfl
  funext w
  refine sum_congr rfl fun t ht => ?_
  have hv := translated he m j (fun i hi => h₀ i hi t ht)
  rw [← hv]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane

module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Energy

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! From positivity of two displaced dilations to a bound on the symmetric
sum of a translation and its special-conformal adjoint. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t : ℝ}

def Transverse (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) : Prop :=
  ∀ i : Fin 3, ∃ r : ℝ, 0 < r ∧ ∀ {ι : Type} [Fintype ι] (a : ι → Word) (c : ι → ℝ),
    r * |⟪combine a c (vector G Δ),
      combine a c (Word.P G Δ i) + combine a c (Word.K G Δ i)⟫_ℝ| ≤
      ⟪combine a c (vector G Δ), combine a c (Word.D G Δ)⟫_ℝ

def Polar (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (i : Fin 3) (r : ℝ) : Prop :=
  ∀ p : Raw, r * |⟪lift G Δ p, X₀ G Δ i p⟫_ℝ| ≤ ⟪lift G Δ p,D₀ G Δ p⟫_ℝ

theorem Transverse.polar (h : Transverse G Δ) (i : Fin 3) : ∃ r, 0 < r ∧ Polar G Δ i r := by
  obtain ⟨r, hr, he⟩ := h i
  refine ⟨r,hr,fun p => ?_⟩
  rw [X₀_apply,P₀,K₀,D₀,← lin_vector,lin_combine,lin_combine,lin_combine,lin_combine]
  exact he _ _

variable {i : Fin 3} {r : ℝ}

theorem Polar.pair (h : Polar G Δ i r) (hc : G.IsConformal (fun _ => Δ)) (hr : 0 < r)
    (p q : Raw) :
    2 * r * |⟪lift G Δ p,X₀ G Δ i q⟫_ℝ| ≤

      ⟪lift G Δ p,D₀ G Δ p⟫_ℝ + ⟪lift G Δ q,D₀ G Δ q⟫_ℝ := by
  let z (u : Raw) := ⟪lift G Δ u, X₀ G Δ i u⟫_ℝ
  have he : z (p+q) - z (p-q) = 4 * ⟪lift G Δ p,X₀ G Δ i q⟫_ℝ := by
    simp only [z,map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,
      X₀_symm hc q p i]
    ring
  have hu := mul_le_mul_of_nonneg_left (abs_sub (z (p+q)) (z (p-q))) hr.le
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),mul_add] at hu
  have ha : r * |z (p+q)| ≤ _ := h (p+q)
  have hb : r * |z (p-q)| ≤ _ := h (p-q)
  simp only [map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right] at ha hb
  linarith only [hu,ha,hb]

private theorem normalize {u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ a b : ℝ, 0 < a → 0 < b → 2 * a * b * x ≤ a^2 * u^2 + b^2 * v^2) :
    x ≤ u * v := by
  have he : Tendsto (fun e : ℝ => (u+e)*(v+e)) (𝓝[>] 0) (𝓝 (u*v)) := by
    have ht : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using (ht.const_add u).mul (ht.const_add v)

  refine ge_of_tendsto he ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have hp : 0 < e := he
  have ha : 0 < v+e := by positivity
  have hb : 0 < u+e := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu
    (le_add_of_nonneg_right hp.le) 2) (sq_nonneg (v+e))
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv
    (le_add_of_nonneg_right hp.le) 2) (sq_nonneg (u+e))
  apply le_of_mul_le_mul_left _ (show 0 < 2*(v+e)*(u+e) by positivity)
  linarith only [h₁,h₂,h _ _ ha hb]

def Deep (t : ℝ) : Prop := UnitRadius t ∧ UnitRadius (Real.exp 1 * t)

theorem Deep.energy (h : Deep t) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (p : Raw) :
    ⟪lift G Δ (shrink Δ h.1 p), D₀ G Δ (shrink Δ h.1 p)⟫_ℝ ≤ ‖lift G Δ p‖^2 := by
  rw [lift_shrink,D₀]
  have he := energy_bound hc hb h.1 one_pos h.2 p
  linarith only [he,sq_nonneg ‖lift G Δ p‖]

theorem Polar.scaled (h : Polar G Δ i r) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hr : 0 < r) (ht : Deep t) (hs : Deep s) (p q : Raw) :
    r * |⟪lift G Δ (shrink Δ ht.1 p), X₀ G Δ i (shrink Δ hs.1 q)⟫_ℝ| ≤
      ‖lift G Δ p‖ * ‖lift G Δ q‖ := by

  refine normalize (norm_nonneg _) (norm_nonneg _) fun a b ha hb' => ?_
  have he := (h.pair hc hr (shrink Δ ht.1 (a • p)) (shrink Δ hs.1 (b • q))).trans
    (add_le_add (ht.energy hc hb _) (hs.energy hc hb _))
  simp only [map_smul,real_inner_smul_left,real_inner_smul_right,abs_mul,abs_of_pos ha,
    abs_of_pos hb',norm_smul,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hb'.le,mul_pow] at he
  linarith only [he]

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

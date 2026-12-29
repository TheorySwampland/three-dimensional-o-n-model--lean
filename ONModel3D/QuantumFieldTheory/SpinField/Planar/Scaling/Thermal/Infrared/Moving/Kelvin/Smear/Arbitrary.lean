module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Smear.Transfer
import Mathlib.Order.Filter.CountablyGenerated
import Mathlib.Topology.Compactness.SigmaCompact

/-! A compact exhaustion retains all local square bounds on a
countably generated filter, so the original observation filter can be arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT Set
open scoped Topology
open Stress.Multiple.Expansion.Window (kelvin Valid)
open Uniqueness.Rank.Radial.Angular
open Uniqueness.Rank.Radial.Angular.Lattice (Angle)
open Planar.Recovery.Layer.Match.Sphere (unit)

variable {n : ℕ} {g : Fin n → RealTest}

theorem transfer_any {ι : Type*} {l : Filter ι} {Δ c : ℝ}
    {a b : ι → Spacing} (ha : Tendsto (fun i => (a i).val) l (𝓝 0))
    (E : ι → Angle →L[ℝ] ℝ) (q : Fin n → Bool) (hg : Valid g)
    (hcost : ∀ D : Set (Point 2), IsCompact D → (∀ x ∈ D, (1 / 2 : ℝ) < ‖x‖) →
      ∃ M : ℝ, ∀ᶠ i in l,
        MemLp (fun y => E i (plain (a i) (b i) q y)) 2 (Response.domain D n) ∧
        Response.cost (Response.domain D n) (fun y => E i (plain (a i) (b i) q y)) ≤ M)
    (ht : Tendsto (fun i => E i (smear (a i) (b i) q (kelvin (Δ / 2) ∘ g))) l (𝓝 c)) :
    Tendsto (fun i => ∫ z, E i (Response.mark Δ unit (a i) (b i) q z) * Response.tensor g z)
      l (𝓝 c) := by
  let U : Set (Point 2) := {x | (1 / 2 : ℝ) < ‖x‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let K := CompactExhaustion.choice U
  let C (j : ℕ) : Set (Point 2) := Subtype.val '' K j
  have hC (j : ℕ) : IsCompact (C j) := (K.isCompact j).image continuous_subtypeVal
  have hCU (j : ℕ) : C j ⊆ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hcover (D : Set (Point 2)) (hD : IsCompact D) (hDU : D ⊆ U) :
      ∃ j, D ⊆ C j := by
    have hD' : IsCompact ((Subtype.val : U → Point 2) ⁻¹' D) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
      · exact hD
      · exact fun x hx => ⟨⟨x, hDU hx⟩, rfl⟩
    obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact hD'
    exact ⟨j, fun x hx => ⟨⟨x, hDU hx⟩, hj hx, rfl⟩⟩
  let F (i : ι) (y : Config 2 n) := E i (plain (a i) (b i) q y)
  choose M hM using fun j => hcost (C j) (hC j) fun _ hx => hCU j hx
  let V (j : ℕ) : Set ι := {i |
    MemLp (F i) 2 (Response.domain (C j) n) ∧ Response.cost (Response.domain (C j) n) (F i) ≤ M j}
  let A (i : ι) := (a i).val
  let B (i : ι) := E i (smear (a i) (b i) q (kelvin (Δ / 2) ∘ g))
  let l' := (comap A (𝓝 0) ⊓ comap B (𝓝 c)) ⊓ ⨅ j, 𝓟 (V j)
  have hl : l ≤ l' := le_inf
    (le_inf (map_le_iff_le_comap.mp ha) (map_le_iff_le_comap.mp ht))
    (le_iInf fun j => le_principal_iff.mpr (hM j))
  let : l'.IsCountablyGenerated := by dsimp [l']; infer_instance
  have ha' : Tendsto A l' (𝓝 0) := map_le_iff_le_comap.mpr (inf_le_left.trans inf_le_left)
  have ht' : Tendsto B l' (𝓝 c) := map_le_iff_le_comap.mpr (inf_le_left.trans inf_le_right)
  refine (transfer ha' E q hg ?_ ht').mono_left hl
  intro D hD hd
  obtain ⟨j, hj⟩ := hcover D hD hd
  have hμ : Response.domain D n ≤ Response.domain (C j) n := by
    change Measure.pi (fun _ : Fin n => volume.restrict D) ≤
      Measure.pi (fun _ : Fin n => volume.restrict (C j))
    rw [← Measure.restrict_pi_pi, ← Measure.restrict_pi_pi]
    exact Measure.restrict_mono_set _ (Set.pi_mono fun _ _ => hj)
  have hev : ∀ᶠ i in l', i ∈ V j :=
    le_principal_iff.mp (inf_le_right.trans (iInf_le _ j))
  refine ⟨M j, hev.mono fun i hi => ⟨hi.1.mono_measure hμ, ?_⟩⟩
  exact (integral_mono_measure hμ (.of_forall fun _ => sq_nonneg _) hi.1.integrable_sq).trans hi.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin
end

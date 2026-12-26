module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Tie
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Moving
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Green
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Zone
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Strict
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Direct
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Diagonal

/-! The sampled eight-spin estimate is uniform on moving compact
sets of mediators. Only the two- and four-point entries of its
upper bound pass to limits here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate

open Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open Quad (d)
open Gram (physical g f b)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

variable {x y u v : Point 2} {P Q T U : Pair} {H C s t R : ℝ}
  {ι : Type*} {l : Filter ι} {k : ι → ℕ} {X Y : ι → Pair}

theorem moving_pair (h : Quad.Data ν S z μ Δ α) (hk : Tendsto k l atTop)
    (hi : Quad.Cross P.1 P.2 Q.1 Q.2) (hx : Tendsto X l (𝓝 P)) (hy : Tendsto Y l (𝓝 Q)) :
    Tendsto (fun i => f (Gram.read ν z (k i)) (X i) (Y i)) l (𝓝 (f (padded ν z) P Q)) :=
  moving_tie h hk hi hx hy

theorem moving_green (h : Quad.Data ν S z μ Δ α) (hk : Tendsto k l atTop)
    {a b : ι → Point 2} (hi : x ≠ y) (hx : Tendsto a l (𝓝 x)) (hy : Tendsto b l (𝓝 y)) :
    Tendsto (fun i => g (Gram.read ν z (k i)) (a i) (b i)) l (𝓝 (g (padded ν z) x y)) := by
  change Tendsto _ _ (𝓝 (g (physical ν z) x y))
  rw [g_eq h hi]
  exact moving_g h hk hi hx hy

private theorem both_ends (hx : Tendsto X l (𝓝 P)) {p : ι → Point 2 → Prop}
    (hp : ∀ u ∈ ends P, ∀ y : ι → Point 2, Tendsto y l (𝓝 u) →
      ∀ᶠ i in l, p i (y i)) : ∀ᶠ i in l, ∀ u ∈ ends (X i), p i u := by
  filter_upwards [hp P.1 (by simp [ends]) _ hx.fst_nhds, hp P.2 (by simp [ends]) _ hx.snd_nhds]
    with i h₁ h₂
  simp [ends,h₁,h₂]

theorem moving_strict (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C)
    (hz : Zone H s t R P Q T U) (hk : Tendsto k l atTop)
    (hx : Tendsto X l (𝓝 T)) (hy : Tendsto Y l (𝓝 U)) :
    ∀ᶠ i in l, Strict (Gram.read ν z (k i)) P Q (X i) (Y i)
      (cap Δ s) (cap Δ t) (ratio Δ H) (left Δ α C s P) (right Δ α C H t R Q) := by
  obtain ⟨he,hp,hq,ha,hu,hm,h₁,h₂⟩ := strict h hb hz
  have far (u v) (hu : u ∈ ends T ++ ends U) (hv : v ∈ ends T ++ ends U) :
      Quad.Cross Q.1 Q.2 u v :=
    ⟨Quad.away hz.remote (hz.far u hu).1, Quad.away hz.remote (hz.far v hv).1,
      Quad.away hz.remote (hz.far u hu).2, Quad.away hz.remote (hz.far v hv).2⟩
  have near (u v) (hu : u ∈ ends T ++ ends U) (hv : v ∈ ends T ++ ends U) :
      Quad.Cross P.1 P.2 u v :=
    ⟨Quad.away hz.pos (hz.lower hu), Quad.away hz.pos (hz.lower hv),
      Quad.beyond hz.pos hz.small (hz.lower hu), Quad.beyond hz.pos hz.small (hz.lower hv)⟩
  have hT : T.1 ∈ ends T ++ ends U := by simp [ends]
  simp only [Strict,eventually_and]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ((moving_green h hk (Quad.away hz.pos (hz.lower hT)) tendsto_const_nhds hx.fst_nhds
      ).const_mul (ratio Δ H)).eventually (lt_mem_nhds he)
  · exact (moving_pair h hk (P := P) (Q := T) (near _ _ hT (by simp [ends]))
      tendsto_const_nhds hx).eventually (gt_mem_nhds hp)
  · exact (moving_pair h hk (P := Q) (Q := U) (far _ _ (by simp [ends]) (by simp [ends]))
      tendsto_const_nhds hy).eventually (gt_mem_nhds hq)
  · refine both_ends hy fun v hv y hy' => ?_
    have h₀ := near T.1 v hT (List.mem_append_right _ hv)
    exact ((moving_pair h hk (P := P) (Q := (T.1,v)) h₀ tendsto_const_nhds
      (hx.fst_nhds.prodMk_nhds hy')).const_mul (cap Δ s)).eventually (gt_mem_nhds (ha v hv))
  · exact (moving_pair h hk (P := Q) (Q := T) (far _ _ hT (by simp [ends]))
      tendsto_const_nhds hx).eventually (gt_mem_nhds hu)
  · refine both_ends hx fun u hu' x hx' => both_ends hy fun v hv y hy' => ?_
    have h₀ := List.mem_append_left (ends U) hu'
    have h₃ := List.mem_append_right (ends T) hv
    exact ((moving_pair h hk (P := Q) (Q := (u,v)) (far _ _ h₀ h₃) tendsto_const_nhds
      (hx'.prodMk_nhds hy')).eventually (gt_mem_nhds (hm u hu' v hv).1)).and
        ((moving_pair h hk (P := Q) (Q := (v,u)) (far _ _ h₃ h₀) tendsto_const_nhds
          (hy'.prodMk_nhds hx')).eventually (gt_mem_nhds (hm u hu' v hv).2))
  · refine both_ends hx fun u hu' x hx' => ?_
    exact (moving_green h hk (Quad.away hz.pos (hz.near u hu').1) tendsto_const_nhds hx'
      ).eventually (gt_mem_nhds (h₁ u hu'))
  · refine both_ends hy fun v hv y hy' => ?_
    exact (moving_green h hk (Quad.away hz.middle (hz.mid v hv).1) tendsto_const_nhds hy'
      ).eventually (gt_mem_nhds (h₂ v hv))

theorem on_compact {B : Set (Pair × Pair)} (hB : IsCompact B)
    {p : ℕ → Pair → Pair → Prop}
    (hp : ∀ x ∈ B, ∀ᶠ e : (Pair × Pair) × ℕ in 𝓝 x ×ˢ atTop, p e.2 e.1.1 e.1.2) :
    ∀ᶠ k in atTop, ∀ x ∈ B, p k x.1 x.2 := by
  have he : ∀ᶠ e : (Pair × Pair) × ℕ in 𝓝ˢ B ×ˢ atTop, p e.2 e.1.1 e.1.2 :=
    hB.mem_nhdsSet_prod_of_forall hp
  exact (tendsto_prod_swap.eventually he).curry.mono fun _ hk x hx =>
    mem_of_mem_nhds (hk.filter_mono (nhds_le_nhdsSet hx))

theorem diagonal (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C)
    {B : Set (Pair × Pair)} (hB : IsCompact B) (hz : ∀ x ∈ B, Zone H s t R P Q x.1 x.2) :
    ∀ᶠ k in atTop, ∀ x ∈ B,
      b (Gram.read ν z k) P Q x.1 x.2 ≤
        (1+8*ratio Δ H)*left Δ α C s P*right Δ α C H t R Q := by
  refine on_compact (p := fun k T U => b (Gram.read ν z k) P Q T U ≤
    (1+8*ratio Δ H)*left Δ α C s P*right Δ α C H t R Q) hB fun x hx => ?_
  have hs := hz x hx
  have he : Tendsto Prod.fst (𝓝 x ×ˢ (atTop : Filter ℕ)) (𝓝 x) := tendsto_fst
  exact (moving_strict h hb hs tendsto_snd he.fst_nhds he.snd_nhds).mono fun _ ht =>
    Gram.read_bound h.free z _ (price h hb hs) (relax ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate
end

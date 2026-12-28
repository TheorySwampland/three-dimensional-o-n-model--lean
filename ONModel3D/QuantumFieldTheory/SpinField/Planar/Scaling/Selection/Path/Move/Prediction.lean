module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

/-! Read the next visit from the retained graphs without comparing derivatives at the target. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ℕ} {a w : ℕ → ℝ} {x : ℕ → X} {p q : Family ℕ X E} {u : Family ℕ X X}

variable {Z : ℕ → E} {cut : ℕ → ℕ → E →L[ℝ] E}
    {layers : ℕ → ℕ → Family ℕ X E}

/-- Retain just the value at the new position. A reserve at each fixed degree
suffices, since the depth is chosen after the finite list of required degrees. -/
theorem predict (h : Estimate l a p Z cut layers) (ha : PositiveScale l a)
    (hx : ∀ᶠ n in l, ‖x n‖ ≤ a n) (hp : Prediction l x a Z cut layers) :
    Agree l a (values p (fun _ => x)) (fun _ => Z) := by
  have hb := h.depth_bounds ha
  have hu := hp.substitution ha
  have he : x =O[l] a := IsBigO.of_norm_eventuallyLE hx
  have ht := he.trans_tendsto ha.zero
  intro N
  filter_upwards [eventually_ge_atTop N] with k hk
  have hext : ∀ᶠ B in atTop, ∀ i ∈ range (k+1),
      (fun n => restrict (cut B) p n i - p n i) =O[l] fun n => a n ^ N :=
    (eventually_all_finset _).mpr fun i _ => hb.exterior i N
  obtain ⟨B,hZ,ho⟩ := ((hb.stationary N).and hext).exists
  obtain ⟨j,hj,hi⟩ := hb.interior hu ht (hx.and (ha.zero.eventually_le_const zero_lt_one)) B N k
  have hh := (hb.bounded.tail ht hj).trans (power he ha.zero (Nat.le_succ_of_le hk))
  have hm := apply_bound (hb.continuous B) hh
  simp only [one_mul, map_sub] at hm
  have hr := jet_of_coeff (p := restrict (cut B) p) (q := p) ht ho
  refine (((hi.sub hm).add hZ).sub hr).congr_left fun n => ?_
  rw [sub_sub_sub_cancel_left,sub_add_sub_cancel,jet_restrict,sub_sub_sub_cancel_left]
  rfl

omit [NormedSpace ℝ X] in
theorem scale_bound {m : ℕ} (hw : Tendsto w l (𝓝 0)) (hx : x =O[l] w) (hm : 0 < m) :
    scale x w m =O[l] w := by
  have he := norm_power hw hm
  simp only [← norm_pow,isBigO_norm_left,pow_one,isBigO_norm_right] at he
  exact hx.norm_left.add he

open Meet.Weight

variable {Ω : Type*} {S : Space Ω E F} {K : ℕ → ℝ} {m : ℕ}
    {g : ℕ → ℕ → FormalMultilinearSeries ℝ X E}

theorem Adjacent.of_graph (hw : PositiveScale l w) (hx : x =O[l] w) (hm : 0 < m)
    (hK : ∀ᶠ n in l, 0 ≤ K n) (hk : window w =o[l] K)
    (he : ∀ᶠ n in l, origin (p (n+1)) = Z n)
    (hp : Data l S (threshold w K) (actual w K) p Z g)
    (hg : Graph.Decomposition l x (scale x w m) Z (S.cut (scale x w m))
      (S.layer (scale x w m) g)) :
    Adjacent l w x p := by
  have hs : Small l x w := ⟨hx.trans_tendsto hw.zero,hw.zero,hw.pos.mono fun _ h => h.le⟩
  have ha := hs.positive hw.pos hm
  have hn : ∀ᶠ n in l, ‖x n‖ ≤ scale x w m n :=
    hs.nonneg.mono fun _ hi => le_add_of_nonneg_right (pow_nonneg hi _)
  have hu := hp.estimate ha (room hs hw.pos hm hK hk)
  exact ((predict hu ha hn (hg.prediction ha)).of_scale (scale_bound hw.zero hx hm)).trans
    (Agree.eq fun _ => he.mono fun _ hi => hi.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end

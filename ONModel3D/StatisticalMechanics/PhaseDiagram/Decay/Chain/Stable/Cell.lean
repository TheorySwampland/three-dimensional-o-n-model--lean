module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Place

/-! Labels at a small distance `δ` from the points of a word, item 8 of decay-vanish.md, section
four. A cell of rank zero is a point with its content, a cell of positive rank is one ordinary
label on the diagonal through its base, at distance `δ` times its rank, so labels of different
rank differ in every coordinate. For all small `δ` the cells are apart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

/-- A content at a base point, or a label close to it. -/
structure Cell where
  /-- The point to which the cell belongs. -/
  base : Space
  /-- Zero at the base point, otherwise the position on the diagonal. -/
  rank : ℕ
  /-- The content. -/
  kind : Kind

/-- The direction with equal coordinates. -/
def diagonal : Space := WithLp.toLp 2 fun _ => 1

/-- The position at the distance `δ`. -/
def Cell.point (x : Cell) (δ : ℝ) : Space := x.base + (δ * x.rank) • diagonal

/-- The weight of a cell, the distance from its base. -/
def Cell.cost (x : Cell) (δ : ℝ) : ℝ := if x.rank = 0 then 1 else δ * x.rank * ‖diagonal‖

/-- The points and contents of the cells. -/
def place (T : List Cell) (δ : ℝ) : List (Space × Kind) := T.map fun x => (x.point δ,x.kind)

/-- The product of the weights. -/
def price (T : List Cell) (δ : ℝ) : ℝ := (T.map fun x => x.cost δ).prod

/-- Cells with pairwise different positions for small `δ`. Every base point has an axis on which
it is separated from the other ones. -/
structure Good (L : ℕ) (T : List Cell) : Prop where
  apart : T.Pairwise fun x y => x.rank = y.rank → x.rank = 0 ∧ x.base ≠ y.base
  single : ∀ x ∈ T, x.rank ≠ 0 → ∃ t, x.kind = .single t
  free : ∀ x ∈ T, x.rank = 0 → ∃ a : Fin 3, ∀ y ∈ T, y.rank = 0 → y.base ≠ x.base →
    x.base a ≠ y.base a
  inside : ∀ x ∈ T, ‖x.base‖ < L

/-- The conditions on `δ`. -/
def Fit (L : ℕ) (T : List Cell) (δ : ℝ) : Prop :=
  0 < δ ∧ (∀ x ∈ T, ‖x.point δ‖ + δ / 16 < L) ∧ ∀ x ∈ T, ∀ y ∈ T, ∀ a : Fin 3,
    (x.rank ≠ y.rank ∨ x.base a ≠ y.base a) → δ / 4 < |x.point δ a - y.point δ a|

variable {L : ℕ} {δ : ℝ} {T T' : List Cell} {x y : Cell}

theorem diagonal_apply (a : Fin 3) : diagonal a = 1 := rfl

theorem norm_diagonal_pos : 0 < ‖diagonal‖ := norm_pos_iff.mpr fun h => by
  have := congrArg (fun v : Space => v 0) h
  simp [diagonal_apply] at this

theorem point_apply_cell (x : Cell) (δ : ℝ) (a : Fin 3) :
    x.point δ a = x.base a + δ * x.rank := by
  simp [Cell.point,diagonal_apply]

theorem point_zero (h : x.rank = 0) (δ : ℝ) : x.point δ = x.base := by simp [Cell.point,h]

theorem continuous_point (x : Cell) : Continuous x.point :=
  continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)

theorem Good.perm (h : Good L T) (hp : T.Perm T') : Good L T' :=
  ⟨(hp.pairwise_iff fun {_ _} h1 h2 => ⟨h2.trans (h1 h2.symm).1,(h1 h2.symm).2.symm⟩).mp h.apart,
    fun x hx => h.single x (hp.mem_iff.mpr hx),
    fun x hx hr => (h.free x (hp.mem_iff.mpr hx) hr).imp fun _ h1 y hy =>
      h1 y (hp.mem_iff.mpr hy),fun x hx => h.inside x (hp.mem_iff.mpr hx)⟩

theorem Good.sub (h : Good L T) (hp : T'.Sublist T) : Good L T' :=
  ⟨h.apart.sublist hp,fun x hx => h.single x (hp.subset hx),
    fun x hx hr => (h.free x (hp.subset hx) hr).imp fun _ h1 y hy => h1 y (hp.subset hy),
    fun x hx => h.inside x (hp.subset hx)⟩

theorem Good.tail (h : Good L (x :: T)) : Good L T := h.sub (List.sublist_cons_self _ _)

/-- The content of a base point does not matter. -/
theorem Good.change (h : Good L (x :: T)) (hx : x.rank = 0) (κ : Kind) :
    Good L (⟨x.base,x.rank,κ⟩ :: T) := by
  obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h.apart
  refine ⟨List.pairwise_cons.mpr ⟨h1,h2⟩,fun y hy hr => ?_,fun y hy hr => ?_,fun y hy => ?_⟩
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact absurd hx hr
    · exact h.single y (List.mem_cons_of_mem _ hy) hr
  · obtain ⟨a,ha⟩ : ∃ a : Fin 3, ∀ z ∈ x :: T, z.rank = 0 → z.base ≠ y.base →
        y.base a ≠ z.base a := by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.free x List.mem_cons_self hx
      · exact h.free y (List.mem_cons_of_mem _ hy) hr
    refine ⟨a,fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ha x List.mem_cons_self
    · exact ha z (List.mem_cons_of_mem _ hz)
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact h.inside x List.mem_cons_self
    · exact h.inside y (List.mem_cons_of_mem _ hy)

/-- All small distances fit. -/
theorem Good.fit (h : Good L T) : ∀ᶠ δ in 𝓝[>] (0:ℝ), Fit L T δ := by
  have h0 : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have hle : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  refine h0.and (((eventually_all_finite T.finite_toSet).mpr fun x hx => ?_).and
    ((eventually_all_finite T.finite_toSet).mpr fun x hx =>
      (eventually_all_finite T.finite_toSet).mpr fun y hy => eventually_all.mpr fun a => ?_))
  · have h1 : Continuous fun δ : ℝ => ‖x.point δ‖ + δ / 16 :=
      (continuous_point x).norm.add (continuous_id.div_const _)
    refine hle (h1.continuousAt.eventually_lt continuousAt_const ?_)
    simpa [Cell.point] using h.inside x hx
  · by_cases hb : x.base a = y.base a
    · filter_upwards [h0] with δ hδ h1
      have h2 : x.rank ≠ y.rank := h1.resolve_right (not_not.mpr hb)
      rw [point_apply_cell,point_apply_cell,hb,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
        abs_of_pos hδ]
      have h3 : (1:ℝ) ≤ |(x.rank:ℝ) - y.rank| := by
        have h4 : (1:ℤ) ≤ |(x.rank:ℤ) - y.rank| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast h2))
        exact_mod_cast h4
      nlinarith
    · have h1 : Continuous fun δ : ℝ => |x.point δ a - y.point δ a| := by
        simp only [point_apply_cell]
        fun_prop
      have h2 : ∀ᶠ δ in 𝓝 (0:ℝ), δ / 4 < |x.point δ a - y.point δ a| := by
        refine ContinuousAt.eventually_lt (by fun_prop) h1.continuousAt ?_
        simpa [Cell.point,sub_eq_zero] using hb
      filter_upwards [hle h2] with δ h3 _ using h3

variable (h : Good L (x :: T)) (hf : Fit L (x :: T) δ)

include h hf in
theorem Fit.apart_head {y : Cell} (hy : y ∈ T) : Apart (δ / 16) (x.point δ) (y.point δ) := by
  have h1 := (List.pairwise_cons.mp h.apart).1 y hy
  have h2 := hf.2.2 x List.mem_cons_self y (List.mem_cons_of_mem _ hy)
  have h4 (a : Fin 3) (h3 : x.rank ≠ y.rank ∨ x.base a ≠ y.base a) :
      4 * (δ / 16) < |x.point δ a - y.point δ a| := by linarith [h2 a h3]
  by_cases hr : x.rank = y.rank
  · obtain ⟨h5,h6⟩ := h1 hr
    rw [point_zero h5,point_zero (hr ▸ h5)] at *
    refine ⟨h6,fun a => ?_⟩
    by_cases hb : x.base a = y.base a
    · exact Or.inl hb
    · exact Or.inr (h4 a (Or.inr hb))
  · refine ⟨fun h5 => ?_,fun a => Or.inr (h4 a (Or.inl hr))⟩
    have := h4 0 (Or.inl hr)
    rw [h5,sub_self,abs_zero] at this
    linarith [hf.1]

include h hf in
theorem Fit.axis : ∃ a : Fin 3, ∀ v ∈ place T δ, 4 * (δ / 16) < |x.point δ a - v.1 a| := by
  have h1 := (List.pairwise_cons.mp h.apart).1
  obtain ⟨a,ha⟩ : ∃ a : Fin 3, ∀ y ∈ T, x.rank ≠ y.rank ∨ x.base a ≠ y.base a := by
    by_cases hx : x.rank = 0
    · obtain ⟨a,ha⟩ := h.free x List.mem_cons_self hx
      refine ⟨a,fun y hy => or_iff_not_imp_left.mpr fun hr => ?_⟩
      have hr := not_not.mp hr
      exact ha y (List.mem_cons_of_mem _ hy) (hr ▸ hx) (h1 y hy hr).2.symm
    · exact ⟨0,fun y hy => Or.inl fun hr => hx (h1 y hy hr).1⟩
  refine ⟨a,fun v hv => ?_⟩
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
  have := hf.2.2 x List.mem_cons_self y (List.mem_cons_of_mem _ hy) a (ha y hy)
  dsimp only
  linarith

omit h hf in
theorem Fit.placed (h : Good L T) (hf : Fit L T δ) : Placed L (δ / 16) (place T δ) := by
  refine ⟨List.pairwise_map.mpr ?_,fun v hv => ?_⟩
  · induction T with
    | nil => exact List.Pairwise.nil
    | cons x T ih =>
      exact List.pairwise_cons.mpr ⟨fun y hy => Fit.apart_head h hf hy,ih h.tail
        ⟨hf.1,fun y hy => hf.2.1 y (List.mem_cons_of_mem _ hy),fun y hy z hz =>
          hf.2.2 y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)⟩⟩
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact hf.2.1 x hx

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end

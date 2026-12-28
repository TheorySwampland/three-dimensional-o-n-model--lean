module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Size

/-! Control both sums of local readings at unit radii. The additive error
is paid once per ordered pair or marked triple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin

open Filter MeasureTheory NonGaussian Bridge Threshold
open Relative.Probe (frame frame_span first first_full tendsto_first lifted_points points_total)
open Relative.Weak (State)
open Critical (slidingConstant)
open Long.Margin (bulk)
open Bridge.Prediction (observedSites)
open StatisticalMechanics.PhaseDiagram (spinTwoPoint)
open StatisticalMechanics.PhaseDiagram.XY (freeLaw)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Bridge.Graph I E} {q : I → ℝ} {P : Site → I} {A : Finset Site}
    {D : Finset I} {o : Site} {v : ℕ} {δ : ℝ}

def ceiling : ℝ := Long.Margin.ceiling + 32^6

theorem ceiling_pos : 0 < ceiling :=
  add_pos Long.Margin.ceiling_pos (by norm_num)

theorem card (o : Site) (v : ℕ) :
    ((frame o v).card:ℝ) = 32^3 * (↑(2^v:ℕ):ℝ)^3 := by
  rw [frame, Relative.block, Encounter.cube_card, pow_add]
  push_cast
  ring

def total (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Site) :=
  ∑ x ∈ A, ∑ y ∈ A, twoPoint ν (y-x)

def visits (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Site) :=
  ∑ x ∈ A, first ν x A A

theorem total_le (hν : IsFreeBoundaryState betaChi ν) (o : Site) (v : ℕ) :
    total ν (frame o v) ≤ Long.Margin.ceiling * bulk ν v := by
  have h (x : Site) (hx : x ∈ frame o v) :
      ∑ y ∈ frame o v, twoPoint ν (y-x) ≤ slidingConstant * 32^2 * boxSum ν (2^v) := by
    refine le_trans (b := boxSum ν (32*2^v)) ?_ ?_
    · refine Finset.sum_le_sum_of_injOn (fun y : Site => y-x)
        (fun _ _ _ _ he => sub_left_inj.mp he) ?_ (fun _ _ => le_rfl)
        (fun _ _ _ => twoPoint_nonneg hν _)
      intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact frame_span hx hy
    simpa only [Nat.cast_ofNat] using
      NearLeg.box_multiple hν (by positivity : 0 < (2:ℕ)^v) (by decide : 0 < 32)
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, card, Long.Margin.ceiling, bulk]
  ring

theorem mag_le (hi : Set.InjOn P A) (hc : ∀ x ∈ A, q (P x) = 1)
    (hp : Weak.Strong ν (State.ofGraph g q P) A δ) (he : D = A.image P) :
    Chain.mag g q D ≤ total ν A + (A.card:ℝ)^2 * δ := by
  have h (x : Site) (hx : x ∈ A) (y : Site) (hy : y ∈ A) :
      response g q (P x) (P y) ≤ twoPoint ν (y-x) + δ := by
    rw [Relative.plain_response g (f := P) (w := x) rfl (hc y hy),
      hc x hx, Real.sqrt_one, one_mul]
    exact hp.pair y hy x hx
  simp only [Chain.mag, Chain.row, he, Finset.sum_image hi]
  refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum (h x hx)).trans_eq ?_
  simp only [total, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

theorem probe_le (hi : Set.InjOn P A) (hc : ∀ x ∈ A, q (P x) = 1)
    (hp : Weak.Strong ν (State.ofGraph g q P) A δ) (he : D = A.image P) :
    Chain.probe g q D D ≤ visits ν A + (A.card:ℝ)^3 * δ / 2 := by
  have h (x : Site) (hx : x ∈ A) (y : Site) (hy : y ∈ A) (z : Site) (hz : z ∈ A) :
      pairResponse g q (P x) (P y) (P z) / 2 ≤ (fourPoint ν z z x y + δ) / 2 := by
    rw [Relative.visit_response g (f := P) (w := x) rfl (hc y hy) (hc z hz),
      hc x hx, Real.sqrt_one, one_mul]
    exact div_le_div_of_nonneg_right (hp.visit z hz x hx y hy) zero_le_two
  simp only [Chain.probe, Trial.markMass, he, Finset.sum_image hi]
  refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
    Finset.sum_le_sum (h x hx y hy)).trans_eq ?_
  simp only [visits, first, add_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

theorem mag_upper (hν : IsFreeBoundaryState betaChi ν)
    (hi : Set.InjOn P (frame o v)) (hc : ∀ x ∈ frame o v, q (P x) = 1)
    (hp : Weak.Strong ν (State.ofGraph g q P) (frame o v) δ)
    (hδ : δ ≤ boxSum ν (2^v) / (↑(2^v:ℕ):ℝ)^3) (he : D = (frame o v).image P) :
    Chain.mag g q D ≤ ceiling * bulk ν v := by
  refine (mag_le hi hc hp he).trans ((add_le_add (total_le hν o v)
    (mul_le_mul_of_nonneg_left hδ (sq_nonneg _))).trans_eq ?_)
  rw [card, ceiling, bulk]
  field_simp

theorem mag_limit (hν : IsFreeBoundaryState betaChi ν) (A : Finset Site) :
    Tendsto (fun Λ => Chain.mag (freeGraph betaChi_pos.le Λ) 1 (observedSites Λ A))
      atTop (𝓝 (total ν A)) := by
  rw [StatisticalMechanics.free_unique hν free_at_chi]
  have h := tendsto_freeResponse betaChi_pos.le (Ω := id) (l := atTop)
    (fun S => eventually_ge_atTop S)
  refine (tendsto_finsetSum A fun a _ => tendsto_finsetSum A fun b _ => h a b).congr' ?_
  filter_upwards [eventually_ge_atTop A] with Λ hs
  change ∑ a ∈ A, ∑ b ∈ A, freeResponse betaChi_pos.le Λ a b = _
  conv_lhs => rw [← lifted_points hs]
  simp only [points_total, freeResponse,
    dite_eq_left (And.intro (Subtype.property _) (Subtype.property _)), Chain.mag, Chain.row]

theorem probe_limit (hν : IsFreeBoundaryState betaChi ν) (A : Finset Site) :
    Tendsto (fun Λ => Chain.probe (freeGraph betaChi_pos.le Λ) 1
      (observedSites Λ A) (observedSites Λ A)) atTop (𝓝 (visits ν A)) := by
  refine (tendsto_finsetSum A fun a _ => tendsto_first hν a A A).congr' ?_
  filter_upwards [eventually_ge_atTop A] with Λ hs
  change ∑ a ∈ A, first (freeLaw betaChi Λ) a A A = _
  conv_lhs => rw [← lifted_points hs]
  rw [points_total]
  simp only [Chain.probe, first_full]

theorem upper (hν : IsFreeBoundaryState betaChi ν) (v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {M : ℕ} {S : Arrival}, 16 ≤ M → Guard ν M v S δ →
      ∀ᶠ Λ : Finset Site in atTop,
        let G := freeGraph betaChi_pos.le Λ
        let D := observedSites Λ (frame S.o v)
        Chain.mag S.graph 1 (S.panel v) ≤ Chain.mag G 1 D + ε ∧
          Chain.probe S.graph 1 (S.panel v) (S.panel v) ≤ Chain.probe G 1 D D + ε := by
  let c := 32^3 * (↑(2^v:ℕ):ℝ)^3
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, c^2 * t < ε/2 :=
    (show ContinuousWithinAt (fun t : ℝ => c^2 * t) (Set.Ioi 0) 0 by
      fun_prop).eventually (gt_mem_nhds (by simp [hε]))
  have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, c^3 * t / 2 < ε/2 :=
    (show ContinuousWithinAt (fun t : ℝ => c^3 * t / 2) (Set.Ioi 0) 0 by
      fun_prop).eventually (gt_mem_nhds (by simp [hε]))
  obtain ⟨δ,hδ,ha,hb⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from
    self_mem_nhdsWithin).and (h₁.and h₂)).exists
  refine ⟨δ,hδ,?_⟩
  intro M S hM h
  have hi : Set.InjOn S.P (frame S.o v) :=
    fun _ hx _ hy => h.inj (Arrival.panel_subset hM hx) (Arrival.panel_subset hM hy)
  have hm := mag_le hi (q := 1) (fun _ _ => rfl) h.strong (h.panel_eq hM)
  have hp := probe_le hi (q := 1) (fun _ _ => rfl) h.strong (h.panel_eq hM)
  rw [card] at hm hp
  filter_upwards [(mag_limit hν (frame S.o v)).eventually
      (lt_mem_nhds (sub_lt_self _ (half_pos hε))),
    (probe_limit hν (frame S.o v)).eventually
      (lt_mem_nhds (sub_lt_self _ (half_pos hε)))] with Λ hl hh
  dsimp only [Set.mem_Ioi, c] at ha hb hl hh ⊢
  exact ⟨by linarith only [hm,ha,hl],by linarith only [hp,hb,hh]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin
end

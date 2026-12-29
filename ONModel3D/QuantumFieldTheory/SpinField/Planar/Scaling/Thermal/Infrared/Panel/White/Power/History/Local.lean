module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Reading
import Mathlib.Tactic.Linarith

/-! At each active parent, erase its old answers and then make the
binary choice. The common charge is independent of the unrevealed mark. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Geometry (location)
open Stress.Fixed.Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2

theorem local_grid (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {b : Length.Band} {R : ℕ} {N : ℝ} (t : Grid (XY.freeState b) R N),
      (R:ℝ)*m b ≤ 1 → t.Bounded → ∀ {e : ℝ}, t.Exchange e →
      ∀ {U : Finset Site} (ω : t.Ω U) (i : ℕ), i < t.f → ∀ (F : Finset Site) (f : Ω → ℝ),
        Test f 1 → DependsOn f (F : Set Site) →
        (∀ a, Disjoint F (t.parent (location t.r ω a) i)) →
        t.Local ω i (t.safe ω i) (t.benefitOf f) (fun a z => t.debit K ω i a z + e) := by
  obtain ⟨K,hK,hcharge⟩ := erasure_price ht
  refine ⟨K,hK,?_⟩
  intro b R N t hm hb e he U ω i hi F f hf hF hdis
  constructor
  · intro S _ a _ _ z hz
    obtain ⟨hL,hJ⟩ := t.state_early ω S hz
    simp only [benefitOf,hL,hJ]
  · intro S _ a _ hn z hz j hj
    obtain ⟨hL,hJ⟩ := t.state_before ω hn hz hj
    simp only [benefitOf,hL,hJ]
  · intro S _ a _ _ z hz j hj
    obtain ⟨hL,hJ⟩ := t.state_after ω (insert a S) hz hj
    simp only [benefitOf,hL,hJ]
  · intro a _ z hz j hj
    exact congrArg (· + e) (t.debit_update ω hz hj K)
  intro S _ a ha hn z hs hz j hj
  let o := location t.r ω a
  let L := t.exactAt ω i (insert a S) z
  let J := Record.outside t o i (t.issued ω i S z)
  let H := Record.inside t o i (t.prior ω z i)
  have ha' : a ∈ t.active ω i z := (t.mem_active ω).mpr ⟨ha,hz.ge⟩
  have hout := t.exact_disjoint ω S hi hs ha hz
  have hprev (k : ℕ) (hk : k < i) := t.safe_mono ω hk.le hs
  have heq : Record.inside t o i (t.issued ω i S z) = H := t.inside_issued ω hs ha' hn
  have hu : J ∪ H = t.issued ω i S z := by
    rw [← heq]
    exact Record.outside_union_inside _ _ _ _
  have hd : Disjoint J H := by
    rw [← heq]
    exact Record.outside_disjoint_inside _ _ _ _
  have hpast (p) (hp : p ∈ H) : p ∈ t.prior ω z i := ((Record.mem_inside t).mp hp).1
  have hsep : Record.Separated t H := by
    intro p q hp hq hpq
    exact t.prior_separated ω hprev (hpast p hp) (hpast q hq) hpq
  have hpro (p) (hp : p ∈ J) := t.issued_external ω hi hp
  have hc := hcharge t hm hb ω i z a hi ha' J L F f hf hF (hdis a) hout hpro hd hsep
    (fun p hp => t.prior_outside ω hprev (hpast p hp) ha')
  have hn' : (o,i) ∉ J :=
    fun hp => ((Record.mem_outside t).mp hp).2 (t.center_mem _ _)
  have h₁ := he i hi o (t.outer_neighborhood hi ω ha) L J hout hn' hpro f hf
    (hF.mono fun _ hx => disjoint_left.mp (hdis a) hx)
  simp only [benefitOf]
  rw [t.exact_stop ω ha hn hz,t.issued_stop ω hs ha hn hz,
    t.exact_continue ω S ha hz hj,t.issued_continue ω hs ha hn hz hj]
  conv_lhs => rw [← hu]
  exact hc.trans ((add_le_add h₁ le_rfl).trans_eq (by rw [add_assoc,add_comm e]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Atlas.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single extra spacing avoids the incoming chart and the two cuts. Its range depends only on the size of the fixed incoming catalog. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Atlas

open Metric Set Filter
open Refined.Cell (chartRadius envelope)
open Refined.Congruence
open scoped Classical Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {a b i o d u δ R : ℝ} {c : ℂ}
    {K J : Finset (ℂ × ℝ)}

theorem straight_catalog (hu : u ∈ Ioo (1:ℝ) 2)
    (ha : 0 < a) (hs : 100*a ≤ 1) (hd : a ≤ d) :
    Catalog a 12 (drawnAt straight d) := by
  have g := (straight_rule hu).catalog ha (by linarith only [hs]) hd (le_refl 24)
  refine ⟨?_,g.radius,g.gap⟩
  rintro _ ⟨c,hc,k,_,hk,rfl⟩
  exact ⟨(Section.axis_norm hc).trans (by norm_num),hk.2⟩

theorem choose (hu : u ∈ Ioo (1:ℝ) 2) (hR : 24 ≤ R)
    (hr : ∀ j ∈ K, ‖j.1‖ ≤ R ∧ j.2 ≤ R) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Dyadic.Spaced K a →
    ∀ J : Finset (ℂ × ℝ), J.card ≤ 4 → Catalog a 12 (J : Set (ℂ × ℝ)) →
      ∃ d ∈ Icc a (2*a), Catalog a R (list K straight a d) ∧ Catalog a 12 (source J d) := by
  let C : ℝ := (K.card+39:ℝ)*39 + (4+39)*39
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1/100 by norm_num)),mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < (1/5)/C by positivity))] with a ha hs hl hk J hj hJ
  change 0 < a at ha
  change a < 1/100 at hs
  have hs' : a ≤ 1 := by linarith only [hs]
  have hh : (Fintype.card (Test a K ⊕ Test a J):ℝ)*a^3 ≤ 1/5 := by
    have hh' : (Fintype.card (Test a J):ℝ)*a^2 ≤ (4+39)*39 :=
      (count ha hs' J).trans (by linarith only [show (J.card:ℝ) ≤ 4 by exact_mod_cast hj])
    rw [Fintype.card_sum,Nat.cast_add,pow_succ,← mul_assoc,add_mul]
    exact (mul_le_mul_of_nonneg_right (add_le_add (count ha hs' K) hh') ha.le).trans
      ((mul_comm C a).trans_le ((lt_div_iff₀ hc).mp hl).le)
  let P : Test a K ⊕ Test a J → ℝ → Prop :=
    Sum.elim (hit K straight a a) (hit J straight a a)
  have g := straight_rule hu
  obtain ⟨d,hd,h⟩ := dodge (P := P) ha hh (by
    rintro (l|l)
    · exact hit_width g K a a l
    exact hit_width g J a a l)
  have hm : 100*a ≤ 1 := by linarith only [hs]
  have hi : a ∈ Icc a (2*a) := ⟨le_rfl,by linarith only [ha]⟩
  have hw := ready g ha hm hi hd hk hR hr (fun l => h (.inl l))
  have hw' := no_hit (F := straight) (K := J) ha le_rfl hd.1 (fun l => h (.inr l))
  exact ⟨d,hd,hw.separated,hJ.joined (straight_catalog hu ha hm hd.1)
    (fun _ hj => hw' _ (.inl hj))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Atlas
end

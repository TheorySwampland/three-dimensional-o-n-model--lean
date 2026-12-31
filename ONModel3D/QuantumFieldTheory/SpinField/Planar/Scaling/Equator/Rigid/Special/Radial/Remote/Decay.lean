module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Far.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Far.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Decay
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Far.Collect
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Outer stress decay for a single invariant law, with all spectators
already packed in the central box. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation Critical Filter MeasureTheory NonGaussian
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Planar.Stress.Fixed (Observable)
open Selection.Letter.Packet.Field.Radial
open Mobius Mobius.Table
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ R₀ : ℝ} {s : System Q Δ}
    {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

namespace Remote
open Traction.Far (balanced balanced_clean)

private theorem balanced_member (S : View hν F p s T W κ M δ R₀ Λ) {y : Point 2} {z : Config 2 n}
    (hy : Free₀ R₀ (Fin.cons y z)) (η : Fin n → Mark) (i j : Fin 3) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, place y (scaled Δ e (balanced (W i j))) * array Δ W (fun _ => e) η z ∈
      Clean (beyond R₀) := by
  obtain ⟨ρ,hρ,hs,hf⟩ := exists_apart hy.1 hy.2
  obtain ⟨_,_,ha⟩ := seed_price S.raw S.probe S.cluster S.templates hρ
  filter_upwards [Ioo_mem_nhdsGT (half_pos hρ)] with e he
  have he' : 2*e < ρ := by linarith only [he.2]
  let V : Fin (n+1) → Table := Fin.cons (scaled Δ e (balanced (W i j))) (fun k => seed Δ W e (η k))
  have hV : Apart R₀ (Fin.cons y z) (fun _ => ρ) V := by
    refine ⟨fun _ => hρ,?_,hs,hf⟩
    intro k
    cases k using Fin.cases with
    | succ k => exact (ha e he.1 he' (η k)).1
    | zero =>
      have hb := balanced_clean (template_clean S.templates i j)
      refine clean_mono (inner_unit_ball ?_) (clean_scaled he.1 hb)
      have hsmall := mul_le_of_le_one_right he.1.le (show unit ≤ 1 by unfold unit; norm_num)
      linarith only [he',hsmall,he.1]
  simpa only [Fin.prod_univ_succ,V,Fin.cons_zero,Fin.cons_succ,array] using hV.member

private theorem pack (S : View hν F p s T W κ M δ R₀ Λ) {P : ℝ}
    (hX : Input m X P) (η : Fin 0 → Mark) (z : Config 2 0) :
    ∃ H D : ℝ, ∃ hH : 0 < H, 0 ≤ D ∧ ∀ᶠ e : ℝ in 𝓝[>] 0,
      array Δ W (fun _ => e) η z ∈ Clean (beyond R₀) ∧
      Input (m.shift 0 H hH.le) (fun k => X k * m.read hν (array Δ W (fun _ => e) η z) k) D := by
  obtain ⟨C,hC,hc⟩ := Planar.Stress.Fixed.Construction.WallGate.cost_inner Current.bounded_twist
  have hP : 0 ≤ P := by
    obtain ⟨k,hk⟩ := hX.price.exists
    exact (Planar.Stress.Fixed.prediction_nonneg _ _).trans hk
  have hR := S.size
  let H := 8*R₀
  have hH : 0 < H := by unfold H; positivity
  let l := m.shift 0 H hH.le
  have ha : Apart R₀ z (fun _ => 1) (fun _ => 1) :=
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have hload := Window.load_at hν hR hX l.radius l.scale (by unfold H; linarith only [hR])
    ha (fun i => Fin.elim0 i) (P := fun _ => 1) (B := fun _ => 2)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have he (k) : m.read hν (∏ j : Fin 0, place (z j) 1) k = 1 := by
    rw [Finset.univ_eq_empty,Finset.prod_empty]
    exact funext fun _ => map_one _
  have hl : Input l X (C * P) := by
    refine ⟨hX.finite,?_,?_⟩
    · filter_upwards [hload] with k hk
      obtain ⟨w,hw,_,hw'⟩ := hk
      rw [he,mul_one] at hw'
      rw [← hw']
      exact w.support hw
    filter_upwards [hload,hX.price,l.positive hH] with k hk hp hpos
    obtain ⟨w,hw,hb,hw'⟩ := hk
    rw [he,mul_one] at hw'
    rw [← hw']
    simpa only [zero_add,pow_one,pow_zero,mul_one] using
      Far.front_price w hC hc hpos hw hp hb
  refine ⟨H,C*P,hH,by positivity,.of_forall fun e => ?_⟩
  have hz : array Δ W (fun _ => e) η z = ∏ j : Fin 0, place (z j) 1 := by
    simp only [array,Finset.univ_eq_empty,Finset.prod_empty]
  rw [hz]
  exact ⟨ha.member,by simpa only [he,mul_one] using hl⟩

end Remote

theorem View.far_unmarked (S : View hν F p s T W κ M δ R₀ Λ)
    (hC : Carrier hν m X U K Λ) (hU : (U : Filter ℕ) ≤ atTop)
    {P : ℝ} (hX : Input m X P) (η : Fin 0 → Mark) (z : Config 2 0) :
    Flux.Decays (tensorAt Λ Δ W η z) := by
  have hx : Free₀ R₀ z := ⟨Function.injective_of_subsingleton _,fun i => Fin.elim0 i⟩
  obtain ⟨H,A,hH,hA,hcollect⟩ := Remote.pack S hX η z
  obtain ⟨D,g,hD,hg,hdecay⟩ := Far.decay m hν hH hA S.templates.size.2.2.1
  refine ⟨D,g,hD,hg,?_⟩
  filter_upwards [hdecay,eventually_gt_atTop ‖z‖,eventually_gt_atTop (10*R₀)] with r hr hzr hr₀ y hy i j
  have hy' : Free₀ R₀ (Fin.cons y z) := by
    refine ⟨Fin.cons_injective_iff.mpr ⟨?_,hx.1⟩,?_⟩
    · rintro ⟨k,rfl⟩
      exact (not_lt_of_ge (hy.trans (norm_le_pi_norm z k))) hzr
    · intro k
      cases k using Fin.cases with
      | zero => exact hr₀.trans_le hy
      | succ k => exact hx.2 k
  have hp : 0 < r/64 := by have := (norm_nonneg _).trans_lt hzr; positivity
  refine le_of_tendsto (Remote.balanced_entry S hy' η i j).abs ?_
  filter_upwards [hcollect,Remote.balanced_member S hy' η i j,Ioo_mem_nhdsGT (half_pos hp)] with e hc he hε
  have he' : 2*e < r/64 := by linarith only [hε.2]
  refine le_of_tendsto (Remote.centered_entry S hC hU hX hc.1 hε.1 i j y he).abs ?_
  exact hU (hr y hy hc.2 (scaled_ball S.templates i j hε.1 he') (S.templates.price i j e hε.1 _ he'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end

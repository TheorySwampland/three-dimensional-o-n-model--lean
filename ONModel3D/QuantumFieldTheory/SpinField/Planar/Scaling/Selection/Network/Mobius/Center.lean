module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Limits of images and of norms of tables. The norm of a table is bounded
by its common price also when a field sits at the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius)
open Equator.Rigid (normalizedKernel)
open scoped InnerProductSpace Topology

namespace Table

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ M s : ℝ} {X : Table} {T : ℕ → Table} {T₀ : Table} {V : Set (Point 2)}

theorem Converges.act (hT : Converges atTop T T₀ V) (h : Motion) (hp : h.pole ∉ V) :
    Converges atTop (fun a => Table.act Δ h (T a)) (Table.act Δ h T₀) (h.map '' V) := by
  have hne {x : Point 2} (hx : x ∈ V) : x ≠ h.pole := fun he => hp (he ▸ hx)
  refine hT.push (f := fun _ => h.map) (u := fun _ x => h.weight x^Δ) (fun x₀ hx₀ x hx => ?_)
    fun x hx y hy he => Motion.injective (hne hx) (hne hy) he
  have hsub : ContinuousAt (fun y : Point 2 => y - h.pole) x₀ := (continuous_sub_right _).continuousAt
  have hr : ContinuousAt (fun y : Point 2 => radius (y - h.pole)) x₀ :=
    (OrderedPhase.Flat.continuous_radius.comp (continuous_sub_right _)).continuousAt
  constructor
  · have hc : ContinuousAt h.map x₀ := by
      have hv : Continuous fun v : Point 2 => h.base + h.scale • h.frame.mulVec v := by fun_prop
      have hi : ContinuousAt (fun y : Point 2 => inversion (y - h.pole)) x₀ :=
        ContinuousAt.comp (f := fun y : Point 2 => y - h.pole)
          (Stress.Insertion.Radial.inv_continuousAt (sub_ne_zero.mpr (hne hx₀))) hsub
      exact ContinuousAt.comp (f := fun y : Point 2 => inversion (y - h.pole)) hv.continuousAt hi
    exact hc.tendsto.comp hx
  · have hc : ContinuousAt (fun y => h.weight y^Δ) x₀ := by
      refine ContinuousAt.rpow_const ?_ (Or.inl (Motion.weight_pos (hne hx₀)).ne')
      exact continuousAt_const.div (hr.pow 2) (pow_ne_zero 2 (Motion.offset (hne hx₀)).ne')
    exact hc.tendsto.comp hx

theorem Converges.reflect (hT : Converges atTop T T₀ V) (s : ℝ) :
    Converges atTop (fun a => Table.reflect s (T a)) (Table.reflect s T₀) (turn s '' V) := by
  refine hT.push (f := fun _ => turn s) (u := fun _ _ => 1) (fun x₀ _ x hx => ⟨?_,tendsto_const_nhds⟩)
    (turn_injective s).injOn
  have hc : Continuous (turn s) := by
    unfold turn
    exact continuous_id.update 2 (continuous_const.sub (continuous_apply 2))
  exact (hc.tendsto x₀).comp hx

/-- The reflected norm of an image depends continuously on the table. -/
theorem reflected_tendsto (sys : Letter.Packet.Field.Radial.System Q Δ)
    (hT : Converges atTop T T₀ V) (h : Motion) (hp : h.pole ∉ V)
    (hd : Disjoint (h.map '' V) (turn s '' (h.map '' V))) :
    Tendsto (fun a => value (normalizedKernel Q) (Table.act Δ h (T a) *
      Table.reflect s (Table.act Δ h (T a)))) atTop
      (𝓝 (value (normalizedKernel Q) (Table.act Δ h T₀ * Table.reflect s (Table.act Δ h T₀)))) := by
  have ha := hT.act (Δ := Δ) h hp
  have hs := symmetric sys.geometry.conformal
  refine (ha.mul (ha.reflect s) hd).value (K := fun _ => normalizedKernel Q) ?_ (fun _ => hs) hs
  exact fun n i x x₀ hx ht => (sys.geometry.continuous n i x₀ hx).tendsto.comp ht

theorem image_apart {c : Point 2} {r : ℝ} {h : Motion} (hf : Far h c r 64) (h₀ : h.map c = 0)
    (hs : 2*(h.weight c * r) < s) :
    Disjoint (h.map '' Ball c r) (turn s '' (h.map '' Ball c r)) := by
  have hin : h.map '' Ball c r ⊆ ball 0 (2*(h.weight c * r)) := by
    rintro _ ⟨x,hx,rfl⟩
    have := hf.image hx
    rw [h₀,sub_zero] at this
    exact mem_ball_zero_iff.mpr ((Current.Multiple.norm_le_radius _).trans_lt this)
  exact (apart_below hs).mono hin (Set.image_mono hin)

/-- The norm of a table in the small ball is bounded by its price, also
when a field sits at the center. -/
theorem state_limit (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}, IsRawField F → p ≠ 0 →
      Q ∈ clusterLaws ν F p → Letter.Packet.Field.Radial.System Q Δ →
      ∀ {X : Table} {M : ℝ}, X ∈ Clean (Ball 0 unit) → Moved hν F p Q Δ X 0 unit M →
        ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop,
          ‖state (normalizedKernel Q) Δ (push (nudge a) (fun _ => 1) X)‖ ≤ C*M + η := by
  obtain ⟨C,hC,hc⟩ := controlled hν
  refine ⟨C,hC,?_⟩
  intro F p Q Δ hS hp hQ sys X M hX hM η hη
  have hu := unit_pos
  have hK := sys.geometry.conformal
  have hσ : (1:ℝ)^2 = 1 := one_pow 2
  obtain ⟨hlim,hclean⟩ := nudge_limit hX
  have hM₀ := hM.nonneg hu hQ
  let f := face 0 1 1 one_pos
  have hf : Far f 0 unit 1024 := ⟨hu,by norm_num,by
    rw [face_pole one_pos hσ]
    unfold unit
    norm_num⟩
  have hf' : Far f 0 unit 64 := hf.relax hu le_rfl (by linarith only [hu])
  have hf₀ : f.map 0 = 0 := face_center one_pos hσ
  have hfw : f.weight 0 = 1 := face_weight one_pos hσ
  have hsmall : 8*(2*(f.weight 0 * unit)) < 1*1/2 := by
    rw [hfw]
    unfold unit
    norm_num
  have ht := reflected_tendsto (s := 1*1/2) sys hlim f hf'.pole_off
    (image_apart hf' hf₀ (by linarith only [hsmall,mul_pos (Motion.weight_pos hf.center) hu]))
  have hb := (hc hS hp hQ (mul_pos two_pos (mul_pos (Motion.weight_pos hf.center) hu))
    (act_inside f hX hf' hf₀) (hM f hf₀ hf)).2 _ hsmall
  have hlt : (C*M)^2 < (C*M+η)^2 := pow_lt_pow_left₀ (by linarith only [hη]) (by positivity)
    two_ne_zero
  filter_upwards [hclean,ht.eventually_lt_const (hb.trans_lt hlt)] with a ha hv
  have ha' : push (nudge a) (fun _ => 1) X ∈ Clean (Inner 0 1) :=
    clean_mono (inner_mono (by unfold unit; norm_num)) ha
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← real_inner_self_eq_norm_sq,inner_state hK ha' ha',mul_comm,
    value_face hK one_pos hσ side_inner ha' ha']
  exact hv.le

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end

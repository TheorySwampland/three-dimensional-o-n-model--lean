module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Axis.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Cap

/-! The free reading and all reflected outer readings obey a common bound on separated spin windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

structure LegBound (β : ℝ) (R : ℕ) (l : Observable → ℝ) (C : ℝ) : Prop where
  reader : Reader β R l
  real : Axial.RealPart l
  strong : Strong β 128 l R C

theorem LegBound.congr {f : Observable → ℝ} (h : LegBound β R l C)
    (he : ∀ X : Observable, Continuous X → f X = l X) : LegBound β R f C := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro X Y hX hY
    rw [he _ (hX.add hY),he _ hX,he _ hY,h.reader.add X Y hX hY]
  · intro a X hX
    rw [he _ (hX.const_smul a),he _ hX,h.reader.smul a X hX]
  · intro Λ hΛ X hX
    rw [he _ (continuous_update Λ hX),he _ hX,h.reader.update Λ hΛ X hX]
  · intro w hw t q
    rw [he _ (by unfold Heat.Component.test; exact continuous_finsetProd _ fun i _ => by fun_prop)]
    exact h.real w hw t q
  · intro X hX hd
    rw [he _ hX]
    exact h.strong X hX hd

theorem LegBound.scale (h : LegBound β R l C) (a : ℝ) : LegBound β R (a • l) (|a| * C) :=
  ⟨h.reader.scale _,fun w hw t q => by
    rw [Pi.smul_apply,h.real w hw t q,smul_zero],h.strong.scale _⟩

theorem LegBound.subtract {f : Observable → ℝ} (h : LegBound β R l C) (hf : LegBound β R f B) :
    LegBound β R (l-f) (C+B) :=
  ⟨h.reader.subtract hf.reader,fun w hw t q => by
    rw [Pi.sub_apply,h.real w hw t q,hf.real w hw t q,sub_zero],h.strong.subtract hf.strong⟩

theorem LegBound.weaken (h : LegBound β R l C) (he : C ≤ B) : LegBound β R l B :=
  ⟨h.reader,h.real,h.strong.weaken he⟩

theorem LegBound.project {F : Flip → Observable → ℝ} (j : Fin 3)
    (h : ∀ g, LegBound β R (F g) C) : LegBound β R (projection j F) (8*C) :=
  ⟨projection_reader j fun g => (h g).reader,projection_real j fun g => (h g).real,
    projection_strong j fun g => (h g).strong⟩

namespace Sequence

private theorem ambient (b : Insertion.Base ν S hS p) (ht : Turn s) (hK : 1 ≤ K) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop,
      (Reader (s.β i) (K*s.n i) (mean (s.law i)) ∧
       Strong (s.β i) 128 (mean (s.law i)) (K*s.n i) C) ∧
      ∀ g : Flip, let l := response (s.law i) (g.act (s.a i)) (g.act (s.b i)) (s.N i)
        Reader (s.β i) (K*s.n i) l ∧ Strong (s.β i) 128 l (K*s.n i) C := by
  obtain ⟨A,hA,ha⟩ := expect_bound
  obtain ⟨B,hB,hb⟩ := ht.bound K hK
  refine ⟨max A B,hB.trans_le (le_max_right ..),?_⟩
  filter_upwards [s.rows b,hb,ht.outside K hK] with i hr hi ho
  refine ⟨⟨expect_reader hr _,?_⟩,fun g => ⟨Maximum.scale_reader ?_ _,(hi g).weaken (le_max_right ..)⟩⟩
  · intro X hX hd
    have hx := ha _ _ hr _ (Nat.mul_pos hK (s.pos i)) X hX hd
    exact hx.trans (mul_le_mul (le_max_left ..)
      (Truncate.prediction_le_high _ _ (by decide : 0 < 128) hX) (Detect.prediction_nonneg _ _)
      (zero_le_one.trans (hA.trans (le_max_left ..))))
  · refine outer_reader hr fun σ τ hh => ?_
    change XY.re (XY.point (σ (g.act (s.a i))) / XY.point (σ (g.act (s.b i)))) =
      XY.re (XY.point (τ (g.act (s.a i))) / XY.point (τ (g.act (s.b i))))
    rw [hh _ (show g.act (s.a i) ∈ (box (K*s.n i) : Set Site)ᶜ from
      fun h => ho.1 ((g.act_box _ _).mp h)),hh _ (show g.act (s.b i) ∈ (box (K*s.n i) : Set Site)ᶜ from
      fun h => ho.2 ((g.act_box _ _).mp h))]

theorem supply (b : Insertion.Base ν S hS p) (ht : Turn s) (K : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ s.n i →
      ∀ z ∈ box (K*s.n i), ∀ y ∈ box (K*s.n i), 32*(n:ℝ) ≤ ‖y-z‖ →
      ∀ r : ℕ, 1 ≤ r → r ≤ 4*n → ∀ g : Flip,
        LegBound (s.β i) r (s.baseLeg i z y g) (C*level (s.β i) n) ∧
        LegBound (s.β i) r (s.outerLeg i z y g) (C*level (s.β i) n) := by
  obtain ⟨A,hA,ha⟩ := ambient b ht (show 1 ≤ K+4 by omega)
  obtain ⟨B,hB,hb⟩ := leg_price
  refine ⟨A*B,mul_pos hA hB,?_⟩
  filter_upwards [s.rows b,ha] with i hi he n hn hu z hz y hy hd r hr hr' g
  have hw (f : Observable → ℝ) (hf : Reader (s.β i) ((K+4)*s.n i) f ∧
      Strong (s.β i) 128 f ((K+4)*s.n i) A) (hi' : Isotropic f) :
      LegBound (s.β i) r (leg f (g.act z) (g.act y)) (A*B*level (s.β i) n) := by
    have hh := hb _ (Length.in_band hi.band) n (K*s.n i) ((K+4)*s.n i) hn
      (by rw [add_mul]; omega) f A hA.le hf.1 hf.2 _ ((g.act_box _ _).mpr hz)
      _ ((g.act_box _ _).mpr hy) (by rwa [← Flip.act_sub,Flip.norm_act]) r hr hr'
    exact ⟨hh.1,hi'.real hf.1 _ _,hh.2⟩
  exact ⟨(hw _ he.1 (mean_isotropic hi)).congr (fun _ hX => oriented_mean hi _ _ _ hX),
    (hw _ (he.2 g) (response_isotropic hi _ _ _)).congr
      (fun _ hX => oriented_response hi _ _ _ _ _ _ hX)⟩

end Sequence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end

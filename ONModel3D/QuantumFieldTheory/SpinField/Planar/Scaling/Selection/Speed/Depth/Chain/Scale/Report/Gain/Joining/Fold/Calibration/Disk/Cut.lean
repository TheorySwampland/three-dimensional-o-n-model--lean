module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Window

/-! The scalar paid by the complete experiment also bounds the error of every shorter cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Reference Finset Filter Metric
open Acceleration.Register
open Packet (capacity grid seedRegister)
open Reflect.Readout (Reads)
open Normalize (Represents Restores numerator)
open Real (exp)
open scoped Classical Topology

variable {m j n N k p ℓ a : ℕ} {H r u δ s B c v κ C y ρ : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site} {w : ℕ → Finset Site → ℂ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ} {F : Test A}
    {G L : ℂ → Finset Site → ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open History (retain Coefficient)

def selected (m : ℕ) (H : ℝ) (hH : 0 ≤ H) (U : ℕ → Finset Site) (ℓ : ℕ)
    (Z : Tilt A) (M : Finset Site) (L : ℂ → Finset Site → ℂ) :=
  fun t => retain m H hH U ℓ Z M (L t)

def coefficient (L : ℂ → Finset Site → ℂ) (i : ℕ) :=
  fun X => coeff (fun t => L t X) i

theorem Measurement.selected (h : Measurement m H U N Z M F L s B c)
    (geo : Geometry m H r u δ) (ht : t ∈ ball (0:ℂ) s) (ℓ i : ℕ) :
    Coefficient t i (Direct.selected m H geo.positive.le U ℓ Z M L)
      (retain m H geo.positive.le U ℓ Z M (coefficient L i)) := by
  obtain ⟨_,_,_,_,_,hp,_⟩ := h.physical
  unfold Direct.selected retain
  refine Coefficient.sum fun W hw => ?_
  have h₀ : History.Table H (Packet.remaining Z geo.positive.le (seedRegister m M) W)
      t i (fun y => inserted (L y) W) (inserted (coefficient L i) W) :=
    fun T hT => ⟨hp.table t ht _ (History.seed hw hT).1,fun _ => rfl⟩
  exact h₀.value geo U _ _ _

variable [MeasurableSingletonClass A]

theorem Measurement.cut_away (h : Measurement m H U N Z M F L s B c)
    (geo : Geometry m H r u δ) (hs : 0 < s) (hc : 0 ≤ c)
    (hc' : c ≤ Real.log 2/4) (hb : 0 ≤ B) (hℓ : ℓ ≤ N) :
    ∀ t ∈ ball (0:ℂ) s, t ≠ 0 → ∃ (n : ℕ) (r : ℝ),
      r*n ≤ B*‖t‖ ∧ Paid B (exp (c*ℓ)) n r (Z.mean ∅ F t)
        (Direct.selected m H geo.positive.le U ℓ Z M L t) := by
  intro t ht ht₀
  obtain ⟨_,g,f,w,κ,v,y,hf,he,hb',hy,hv,hp⟩ := h.read geo hs hc ht ht₀
  have hy' := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hℓ) hc)).trans hy
  rw [Direct.selected,History.retain_eq geo hf,he]
  refine ⟨_,_,?_,(hb'.layers geo hc hb hℓ hy').start
    hc' hb'.positive hv (Packet.seed_count m (N+1) M)⟩
  exact (mul_le_mul_of_nonneg_right
    (Attach.sumRate_le hb'.positive _ _) (Nat.cast_nonneg _)).trans hp

theorem Measurement.cut (h : Measurement m H U N Z M F L s B c)
    (geo : Geometry m H r u δ) (hs : 0 < s) (hc : 0 ≤ c)
    (hc' : c ≤ Real.log 2/4) (hb : 0 ≤ B) (hℓ : ℓ ≤ N) :
    Cut s B c ℓ 0 (Z.mean ∅ F) (Direct.selected m H geo.positive.le U ℓ Z M L) := by
  refine ⟨fun t ht => (h.selected geo ht ℓ 0).analytic.differentiableAt.differentiableWithinAt,?_⟩
  intro t ht
  rw [Nat.cast_zero,zero_add,mul_one]
  by_cases ht₀ : t = 0
  · subst t
    refine ⟨0,0,by simp,.terminal ?_ ?_⟩
    · simpa using h.bound geo hs hc hc' hb (mem_ball_self hs)
    refine at_origin hs (continuousAt_const.mul ((h.continuous hs).sub
      (h.selected geo (mem_ball_self hs) ℓ 0).analytic.continuousAt).norm) ?_
    intro z hz hn
    obtain ⟨_,_,hp,hq⟩ := h.cut_away geo hs hc hc' hb hℓ z hz hn
    exact (hq.bound (Real.one_le_exp (mul_nonneg hc (Nat.cast_nonneg ℓ))) hb).2.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hp) hb)
  exact h.cut_away geo hs hc hc' hb hℓ t ht ht₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end

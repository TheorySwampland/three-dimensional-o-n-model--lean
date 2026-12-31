module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Weight

/-! Clearing the formal denominator identifies each posterior entry
without a limit argument or a norm on the coefficient ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior

open Finset Filter MeasureTheory Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular times finite_step)
open Cylinder (inject)
open Actual.Reverse (Test lift)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Chain.Scale.Report.Gain.Carrier
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m s k n : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

open Insertion (read earlier isolate recursion earlier_mem)
open Meet.Taylor (table kernel partition series response)
open LocalTest (Density)

theorem identify (e : Estimates hk) (w : Density Unit e) (S : Finset Site) (f : regular hk)
    (Y : ℕ → regular hk)
    (hy : ∀ k : ℕ, (∑ a ∈ antidiagonal k, times (finite_step e S
      (w.entry (Finsupp.single () a.1))) (Y a.2)) =
        finite_step e S (times (w.entry (Finsupp.single () k)) f)) (k : ℕ) :
    read w S f (Finsupp.single () k) = Y k := by
  let g (d : Unit →₀ ℕ) := Y (d ())
  suffices ∀ d, read w S f d = g d by
    simpa only [g,Finsupp.single_eq_same] using this (Finsupp.single () k)
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    have h := isolate w S g d
    have ht : (∑ a ∈ antidiagonal d, times (finite_step e S (w.entry a.1)) (g a.2)) =
        finite_step e S (times (w.entry d) f) := by
      obtain ⟨k,rfl⟩ : ∃ k : ℕ, d = Finsupp.single () k := ⟨_,(single_apply d).symm⟩
      rw [diagonal]
      simpa only [g,Finsupp.single_eq_same] using hy k
    rw [recursion,← ht,h]
    exact sub_eq_iff_eq_add.mpr (congrArg (g d + ·) (sum_congr rfl fun a ha => by
      rw [ih a.2 (earlier_mem ha).2]))

theorem vary_read (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (e : Estimates hk) (H : Update.Layers A) (f : Test A (combine s m)) (k : ℕ) :
    read (density e (inject hk (combine s m) (energy H (combine s m))))
      (box s) (inject hk (combine s m) f) (Finsupp.single () k) =
        inject hk s (Update.vary hc hq s k (fun _ => H) f) := by
  refine identify e _ _ _ (fun j => inject hk s (Update.vary hc hq s j (fun _ => H) f)) ?_ k
  intro j
  simp only [entry,inject_mul,step hc hq]
  rw [← map_sum]
  refine congrArg (inject hk s) (funext fun y => ?_)
  let p := (table q hq (box (combine s m))).posterior (kernel (Meet.Terminal.support hc s)) y
  let L := energy H (combine s m)
  let X := f
  have he := congrArg (PowerSeries.coeff j) ((mul_comm (partition p L)
    (response p L X)).trans (Meet.Taylor.multiply p L X))
  rw [PowerSeries.coeff_mul] at he
  simp only [partition,Meet.Taylor.series_coeff,Pi.one_apply,one_mul] at he
  rw [Finset.sum_apply]
  simp only [Pi.mul_apply,Update.vary,Meet.Coefficient.backward_apply]
  refine he.trans ?_
  refine congrArg p.mean (funext fun x => ?_)
  exact mul_comm _ _

theorem exact_read (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (e : Estimates hk) (H : Update.Layers A) (f : Test A s) (k : ℕ) :
    read (density e (inject hk (combine s m) (energy H (combine s m))))
      (box s) (inject hk s f) (Finsupp.single () k) =
        inject hk s (Update.posterior hc hq s k H f) := by
  rw [← Cylinder.inject_lift hk (le_combine s m) f]
  exact vary_read hc hq e H _ k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior
end

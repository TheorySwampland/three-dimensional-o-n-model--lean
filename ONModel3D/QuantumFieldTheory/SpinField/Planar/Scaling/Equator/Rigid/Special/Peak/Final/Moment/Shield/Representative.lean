module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Shift

/-! A projected price on every reference graph persists after recentering the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter

open Filter MeasureTheory Real Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Source.Cloud (leg)
open Source.Insertion (cov)
open scoped Classical
open StatisticalMechanics
open Equator.Quiet.Profile.Price (Charged mean weight)


variable {Ω D I J : Finset Site} {a v : Site → ℝ} {X Y : Observable} {M N ε : ℝ}
    {R d : ℕ} {t : Site}

theorem charge_move (t : Site) (h : Charged Ω D I a X M) :
    Charged (move t Ω) (move t D) (move t I) (moved t a) (X ∘ shift t) M := by
  obtain ⟨P,hP,hs,hb,he⟩ := h.representative
  refine ⟨h.bounded.translate t,shift_dependsOn h.support t,P ∘ shift t,
    hP.translate t,shift_dependsOn hs t,?_,?_⟩
  · exact (mean_move t D a hP.1.abs).trans_le hb
  intro Y hY hy
  have ht : DependsOn (Y ∘ shift (-t)) (↑(Ω \ I) : Set Site) := by
    refine (shift_dependsOn hy (-t)).mono (Finset.coe_subset.mpr ?_)
    intro i hi
    rw [move_mem,neg_neg,Finset.mem_sdiff,mem_move,mem_move] at hi
    exact Finset.mem_sdiff.mpr hi
  have hy' : IsBoundedObservable (Y ∘ shift (-t)) := hY.translate (-t)
  have hw := he _ hy' ht
  rw [← mean_move (X := X * (Y ∘ shift (-t))) t Ω a (h.bounded.mul hy').1,← mean_move (X := P * (Y ∘ shift (-t))) t Ω a (hP.mul hy').1] at hw
  have hm (Z : Observable) : (Z * (Y ∘ shift (-t))) ∘ shift t = (Z ∘ shift t) * Y :=
    congrArg ((Z ∘ shift t) * ·) (shift_back t Y)
  rwa [hm,hm] at hw

theorem paid_move (t : Site) (h : Paid I a X M) :
    Paid (move t I) (moved t a) (X ∘ shift t) M := by
  constructor
  intro Ω D hi hD
  have hh : I ⊆ move (-t) D := by
    simpa only [show move (-t) (move t I) = I by simpa only [neg_neg] using move_back (-t) I]
      using move_mono (-t) hi
  have he := charge_move t (h.charge hh (move_mono (-t) hD))
  rwa [move_back,move_back] at he

theorem cov_move (t : Site) (Ω : Finset Site) (a : Site → ℝ)
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y) :
    Shield.cov (move t Ω) (moved t a) (X ∘ shift t) (Y ∘ shift t) =
      Shield.cov Ω a X Y := by
  rw [Shield.cov,Shield.cov,mean_move _ _ _ hx.1,mean_move _ _ _ hy.1]
  exact congrArg (· - _) (mean_move t Ω a (hx.mul hy).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end

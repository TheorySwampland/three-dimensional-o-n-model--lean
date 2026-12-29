module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Cofinal
public import UniqueCFT.Entropy.Curve.Pair

/-! A single subsequence of the given realization works for all
separated windows. Only the pairs of finite unions of basis elements
are selected. The arbitrary windows enter after that selection. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Filter MeasureTheory Set Real StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry (planeReading_eq)
open Loop.Time
open Loop.Time.Lower (Pairs Enlargement)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {U : Ultrafilter ℕ}
    {V : Filter Light.Index} [V.NeBot] {A B : Set ℂ} {N : ℝ}

theorem mean_eq (S : Finset Sweep.Site → ℝ) (hN : 0 < N)
    (ha : Sweep.Window A) (hb : Sweep.Window B) :
    Curve.pairMean S N A B = mutualCost S (magnify N A) (magnify N B) := by
  have hp := ha.magnify hN
  have hq := hb.magnify hN
  rw [Curve.pairMean,UniqueCFT.Geometry.mutualInfo,planeReading_eq hp,planeReading_eq hq,
    planeReading_eq (hp.union hq)]
  rfl

theorem select (hν : IsFreeBoundaryState betaChi ν) (hP : Pairs Ω M t V)
    (hE : Enlargement Ω M t V) (hV : V ≤ Light.mesh U) (hU : (U : Filter ℕ) ≤ atTop)
    (ht : Tendsto t U atTop) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hc : CircleCover M 1) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      Curve.PairTransfer (entropy ν) (fun n => exp (t (j n))) Ω M := by
  let f (i : ℕ) (p : ProbeIndex × ProbeIndex) :=
    mutualCost (entropy ν) (magnify (exp (t i)) (probeBase p.1))
      (magnify (exp (t i)) (probeBase p.2))
  obtain ⟨j,hj,h⟩ := cofinal hU f
  refine ⟨j,hj,?_,?_,?_⟩
  · intro A B ha ha' hb hb' hd
    exact hP.finite hV ht hΩ ha ⟨ha.measurableSet,ha'⟩ hb ⟨hb.measurableSet,hb'⟩ hd
  · intro A B ha ha' hb hb' hd y hy
    have hw : Sweep.Window A := ⟨ha.measurableSet,ha'⟩
    have hv : Sweep.Window B := ⟨hb.measurableSet,hb'⟩
    have hf := hP.finite hV ht hΩ ha hw hb hv hd
    obtain ⟨p,q,hp,hq,h₁⟩ := probe_inside hΩ hm hc ha ha' hb hb' hd hf hy
    have hp' := subset_closure.trans hp
    have hq' := subset_closure.trans hq
    have hw' : Sweep.Window (probeBase p) :=
      ⟨(isOpen_probeBase p).measurableSet,ha'.subset hp'⟩
    have hv' : Sweep.Window (probeBase q) :=
      ⟨(isOpen_probeBase q).measurableSet,hb'.subset hq'⟩
    obtain ⟨z,hz,hz'⟩ := exists_between h₁
    have hd' := hd.mono subset_closure subset_closure
    have he := lower hν hP hV ht hΩ (isOpen_probeBase p) hw'
      (isOpen_probeBase q) hv' (hd'.mono hp hq) hz'
    filter_upwards [(h (p,q)).1 y z hz he] with n hn
    rw [mean_eq _ (exp_pos _) hw hv]
    exact hn.trans_le (scaled_mono (Plane.strip hν).submod (exp_pos _) hw' hv' hw hv hp' hq' hd')
  intro A B X Y ha hb hx hx' hy hy' hi hj hd y he
  obtain ⟨p,hp,hp',hw⟩ := probe_outside hx hx' hi
  obtain ⟨q,hq,hq',hv⟩ := probe_outside hy hy' hj
  obtain ⟨z,hz,hz'⟩ := exists_between he
  have h₁ := upper hν hP hE hV ht hΩ hw hv hx ⟨hx.measurableSet,hx'⟩
    hy ⟨hy.measurableSet,hy'⟩ hp' hq' hd hz
  have hd' := (hd.mono subset_closure subset_closure).mono
    (subset_closure.trans hp') (subset_closure.trans hq')
  filter_upwards [(h (p,q)).2 z y hz' h₁] with n hn
  rw [mean_eq _ (exp_pos _) ha hb]
  exact (scaled_mono (Plane.strip hν).submod (exp_pos _) ha hb hw hv hp hq hd').trans_lt hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

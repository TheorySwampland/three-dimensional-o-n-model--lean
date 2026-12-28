module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Harmonic.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Reserve

/-! A single finite analytic reporting table with two independent
sine marks. The tests, gain and margin are fixed before choosing
the calibration window and its positive frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open MeasureTheory Filter NonGaussian Critical Scaling
open Stress.Fixed Scaling.Equator.Window
open Layer.Band (domain)
open Layer.Match
open Piece (Heights Row)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η K ε d : ℝ}
    {q r : ℕ} {A : Type} [Fintype A] [MeasurableSpace A]

structure Fits (ν : ProbabilityMeasure Ω) (ε : ℝ) {q r : ℕ}
    (f : Row q r → RealTest) (R : Vector (Row q r) → Law A) (e : Gain) (d : ℝ) : Prop where
  coarse : 0 < q
  fine : 0 < r
  shape : ∃ t : ℝ, 0 < t ∧ Bump.Shape t f
  stable : ∃ K, Draw.Stable R K
  continuous : ∀ a, Continuous fun x => (R x).mass a
  analytic : ∀ a x, AnalyticAt ℝ (fun u => (R u).mass a) x
  bounds : ∀ t : ℝ, 0 < t → ∀ k : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ a x,
    ‖iteratedFDeriv ℝ k (fun z => (channel e R t z).mass a) x‖ ≤ B
  margin : 0 < d
  terminal : ∀ᶠ L : ℕ in atTop, ∀ (c : Site) (n : ℕ), 4 ≤ n →
    ∀ (T Q : Sensor (A × Bits) c L) (t : ℝ),
    (∀ σ i, ∃ u, T.read σ i = e.response (R 0) (R (Bump.raw ν c L f i σ)) t u) →
    Q.Close T (domain n) d → Q.Small n (domain n) ε

variable {f : Row q r → RealTest} {R : Vector (Row q r) → Law A} {e : Gain}

theorem Fits.zero (h : Fits ν ε f R e d) (j : Row q r) (x : Piece.Position)
    (hx : 1/2 < ‖x‖) : f j x = 0 := by
  obtain ⟨_,_,hf⟩ := h.shape
  exact hf.zero h.coarse h.fine j x hx

theorem Fits.strict (h : Fits ν ε f R e d) (j : Row q r) :
    tsupport ⇑(f j) ⊆ Metric.ball 0 (1/2) := by
  obtain ⟨_,_,hf⟩ := h.shape
  exact hf.strict h.coarse h.fine j

theorem Fits.channel_stable (h : Fits ν ε f R e d) (t : ℝ) :
    ∃ K, Draw.Stable (channel e R t) K := by
  obtain ⟨K,hK⟩ := h.stable
  exact ⟨_,Tag.channel_stable e t hK⟩

theorem Fits.passes (h : Fits ν ε f R e d) {S : LatticeFamily} (hS : IsRawField S)
    (ψ : RealTest) (t : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ n : ℕ, 4 ≤ n → ∀ T Q : Sensor (A × Bits) 0 L,
      (∀ σ i, T.read σ i = channel e R t (fun k => Bump.scale ν L *
        S (Bump.mesh L) σ (Bump.translate i (componentTest (N := 2) k.2 (tests ψ f k.1))))) →
      Q.Close T (domain n) d → Q.Small n (domain n) ε := by
  obtain ⟨_,_,hf⟩ := h.shape
  filter_upwards [h.terminal] with L hl n hn T Q ht hq
  refine hl 0 n hn T Q t (fun σ i => ?_) hq
  rw [ht,Bump.raw_eq ν hS hf h.coarse h.fine]
  exact ⟨_,rfl⟩

theorem select (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hK : 0 < K)
    (hg : ∀ s, Charge.Regular (boxSum ν) (3/2 + η) K s)
    (hA : Ramp.Shell.Average ν) (hε : 0 < ε) :
    ∃ (q r : ℕ) (A : Type) (_ : Fintype A) (_ : MeasurableSpace A)
      (_ : MeasurableSingletonClass A) (f : Row q r → RealTest)
      (R : Vector (Row q r) → Law A) (e : Gain) (d : ℝ), Fits ν ε f R e d := by
  obtain ⟨e,d,hd,he⟩ := reserve hε
  obtain ⟨q,r,m,S,P,t,f,l,s,b,hq,hr,_,ht',hf,_,hs,hb,h⟩ :=
    Harmonic.select hν ht hη hK hg hA (half_pos hε)
  let U := Bump.channel P r m
  let R := Harmonic.rule U l s
  refine ⟨q,r,P.Alphabet (Row q r × Fin 2),inferInstance,inferInstance,inferInstance,
    f,R,e,d,hq,hr,⟨t,ht',hf⟩,Harmonic.stable U l hs,Harmonic.continuous U l s,
    Harmonic.analytic U l s,fun _ hu => Harmonic.tagged_bounds U l e hs hu,hd,?_⟩
  filter_upwards [h] with L hl c n hn T Q u hT hQ
  have hp := hl c n hn _ (Sensor.Close.self _ _ hb.le)
  exact he (R 0) u hp hT hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
end

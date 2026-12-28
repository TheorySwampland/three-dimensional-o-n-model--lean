module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.GridResult
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Prepared

/-! Select an actual magnetic witness for the entire signed
quadratic trial. The local heat placements require only the
short-distance approximation by signed magnetic packets. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature

open Critical Collision Filter MeasureTheory Set
open NonGaussian (betaChi)
open Reheat (profile)
open QFTInfra.Foundation (Point)
open Diagonal (Positions cost gap)
open scoped Topology

variable {ν : State} {t : ℝ} {u : ℕ → ℕ} {m N : ℕ} {K : Fin m → Set (Point 2)}
    {S : LatticeFamily} {p : RealTest} {P Q : FieldLaw 2}
    {d : Marking ν t u} {j : Fin 3} {T : ℕ → Grid K}
    {l : Fin m → Bool} {b : ℕ → ℝ} {w : Fin m → Point 2 → ℝ}
    {s B Δ q M D C : ℝ} {f : Position m → Layer} {X Y : Positions (Fin m) → Layer}

theorem magnetic_trial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop) (ht : 0 ≤ t) (hg : Relative (profile P))
    (hn : 1 ≤ N) (hs : 1 ≤ s)
    (hk : ∀ i, IsCompact (K i)) (hw : ∀ i, Continuous (w i))
    (ho : ∀ i x, x ∉ K i → w i x = 0)
    (hl : ∀ x ∈ support K, Layer.Limit
      (fun y : ℕ × Position m => singleLayer d j T l b y.1 y.2)
      (atTop ×ˢ 𝓝[support K] x) (f x))
    (hd : Dominated d j T l b w)
    (hm : ∀ z, weight w z ≠ 0 → (∀ i, 0 < gap z i) →
      Layer.Limit (fun n => differenceLayer d j T l b n z) atTop (X z) ∧
      Layer.Limit (fun n => sumLayer d j T l b n z) atTop (Y z))
    (hΔ : 0 < Δ) (hq : 4*Δ < q) (hq' : q < 3) (hM : M+11 ≤ D*(q-4*Δ))
    (hC : 0 ≤ C) (hB : C * (∫ z, Diagonal.envelope q z ∂Diagonal.domain (double K)) ≤ B)
    (hfar : ∀ᵐ z ∂Diagonal.domain (double K), (∀ i, s^(-D) < gap z i) →
      ∃ A H : ℝ, 0 ≤ H ∧ 4 * |weight w z| * A * H ≤ C ∧
      (X z).Local (A * cost (2*Δ) z) ∧ (Y z).Local (A * cost (2*Δ) z) ∧
      Nonempty ((X z).Prepared P Δ s N (H * cost (2*Δ) z) (s ^ (-(11:ℝ)))) ∧
      Nonempty ((Y z).Prepared P Δ s N (H * cost (2*Δ) z) (s ^ (-(11:ℝ)))))
    (hnear : ∀ᵐ z ∂Diagonal.domain (double K), (∃ i, gap z i ≤ s^(-D)) →
      ∃ A H : ℝ, 4 * |weight w z| * A * H ≤ C ∧
      (X z).Local (A * cost (2*Δ) z) ∧ (Y z).Local (A * cost (2*Δ) z) ∧
      (X z).Response (H * cost (2*Δ) z * s^M) ∧
      (Y z).Response (H * cost (2*Δ) z * s^M)) :
    ∃ v ∈ localClass P Δ N s, Nonempty (Trial d s B v (read K w f)) := by
  obtain ⟨v,hv,hv'⟩ := Layer.select hν hS hp h hT ht hg hs Δ hn
  refine ⟨v,hv,trial_of_layers hs hk hw ho hl hd hm
    ⟨Δ,q,M,D,C,hΔ,hq,hq',hM,hC,hB,?_,hnear⟩⟩
  filter_upwards [hfar] with z hz ha
  obtain ⟨A,H,hH,hAH,hx,hy,hX,hY⟩ := hz ha
  exact ⟨A,H,hH,hAH,hx,hy,hv' _ _ _ hX,hv' _ _ _ hY⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature

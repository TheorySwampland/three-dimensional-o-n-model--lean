module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Measured.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Observation

/-! The pairing, scalar readings and marker action are taken on one
finite stationary algebra. After projection to a jet, the calibration
uses the intrinsic Euler velocity and no choice of its top coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Terminal Selection.Valuation Measured
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

def StationarySystem (F : ι → MvPowerSeries ι ℝ) (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (B : ι → ι → ℝ) (T : Observation ι α) : Prop :=
  ∀ N : ℕ, ∃ M ≥ N, let A := QuotientRing ι F M
    ∃ (κ : Type) (K : ι → κ → A) (U : Module.End A (κ → A))
      (H : (κ → A) →ₗ[A] (κ → A) →ₗ[A] A) (q : α → A × A),
      (∀ i j, residue F M hz (H (K i) (K j)) = B i j) ∧
      (∀ j, U (K j) - K j = ∑ l, read F M (MvPowerSeries.pderiv j (F l)) • K l) ∧
      ∀ n ≤ M, ∀ ψ : A →ₐ[ℝ] RealJet n,
        let x := fun i => (ψ (read F M (MvPowerSeries.X i))).val
        let y := readPair ψ ∘ q
        (∀ v w, ψ (H v w) = ψ (H w v) ∧ ψ (H (U v) w) = ψ (H v (U w))) ∧
        Equation T x y ∧ projected K U ψ (generator T y) x

variable {F : ι → MvPowerSeries ι ℝ} {hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0}
    {B : ι → ι → ℝ} {T : Observation ι α}

theorem StationarySystem.pairing (h : StationarySystem F hz B T) : StationaryPairing F hz B := by
  intro N
  obtain ⟨M,hm,κ,K,U,H,_,hb,hk,ht⟩ := h N
  exact ⟨M,hm,κ,K,U,H,hb,hk,fun n hn ψ => (ht n hn ψ).1⟩

theorem StationarySystem.response (h : StationarySystem F hz B T) : ResponseSystem F T := by
  intro N
  obtain ⟨M,hm,κ,K,U,_,q,_,hk,ht⟩ := h N
  exact ⟨M,hm,κ,K,U,q,hk,fun n hn ψ => (ht n hn ψ).2⟩

theorem StationarySystem.reading (h : StationarySystem F hz B T) : QuotientReading F T :=
  h.response.reading

theorem StationarySystem.along (h : StationarySystem F hz B T)
    (h0 : ∀ i j, T.seed (T.shift (T.row i) j) = 0) :
    MarkerAlong (fun i => complexSeries ι (F i)) T.response :=
  h.response.along h0

theorem StationarySystem.initial (h : StationarySystem F hz B T)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0) (i j : ι) :
    T.seed (T.shift (T.row i) j) = 0 :=
  h.response.initial hz hd i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end

/-! A local potential from a single family of finite stationary systems.
The initial iterated directional estimates are the only convergence
input. The pairing, response generator and scalar stationary readings
are reconstructed from the same quotient at each cutoff. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open IsLocalRing MvPowerSeries Module UniqueCFT.Rigidity
open UniqueCFT.Rigidity.Arc (complexSeries complexSeries_constant Dependent scalar residual)
open scoped Topology

variable {ι α : Type} [Fintype ι] [DecidableEq ι] {F : ι → MvPowerSeries ι ℝ}
    {T : Terminal.Observation ι α}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Basis ι ℝ E) {B : E →L[ℝ] E →L[ℝ] ℝ} {hz : ∀ i, constantCoeff (F i) = 0}

theorem StationarySystem.potential
    (ht : StationarySystem F hz (fun i j => B (b j) (b i)) T)
    (hp : ∀ u : E, u ≠ 0 → 0 < B u u)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (hg : Branch.Growth T) :
    ∃ r : ℕ, ∃ h : Fin r → (ι → ℝ) → ℝ, (∀ k, AnalyticAt ℝ (h k) 0) ∧
      (∀ x, x ∈ Ideal.span (Set.range fun k => scalar (h k)) ↔
        Dependent (fun i => complexSeries ι (F i)) x) ∧
      ∃ f : E → E, AnalyticAt ℝ f 0 ∧ Relative (fun _ => B) f ∧
      (∀ i, complexSeries ι (F i) - scalar (residual b f i) ∈
        maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range fun k => scalar (h k))) ∧
      (∃ V : ι → Fin r → MvPowerSeries ι ℂ, (∀ i k, Approx.Conv (V i k)) ∧
        ∀ i, scalar (residual b f i) = ∑ k, V i k * scalar (h k)) ∧
      (∃ K > (0:ℝ), ∀ᶠ x in 𝓝 (0:E),
        ‖fun k => h k (b.equivFunL x)‖ ≤ K * ‖f x‖ ∧
        ‖f x‖ ≤ K * ‖fun k => h k (b.equivFunL x)‖) ∧
      ∃ (U : E → ℝ) (a L D δ : ℝ), 0 < a ∧ 0 < L ∧ 0 ≤ D ∧ 0 < δ ∧ δ ≤ 1 ∧
        (∀ᶠ x in 𝓝 (0:E), |U x| ≤ D * ‖f x‖ ^ (1+δ)) ∧
        (∀ᶠ z : E × E in 𝓝 (0,0),
          a * ‖f z.1‖ ^ 2 - L * ‖z.2-z.1-f z.1‖ ^ 2 ≤ U z.2 - U z.1) :=
  ht.pairing.potential_of_observation b hp hd hg (ht.along (ht.initial hd)) ht.reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end

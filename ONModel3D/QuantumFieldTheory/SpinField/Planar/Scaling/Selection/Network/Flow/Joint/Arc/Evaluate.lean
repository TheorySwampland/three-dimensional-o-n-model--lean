module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.One

/-! A measured detector and matched insertions give all the
analytic tests for the period equation at once. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period
open Magnetic.Germ (sample)
open Magnetic.Print (scaled)
open Change (array)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)

variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Nonempty τ]
    {σ₁ σ₂ : Type} [Fintype σ₁] [MeasurableSpace σ₁] [DiscreteMeasurableSpace σ₁]
    [Fintype σ₂] [MeasurableSpace σ₂] [DiscreteMeasurableSpace σ₂]
    {N : Tuning κ} {U : Tuning τ} {V W : Family → ℝ}
    {F : Frame κ} {H : Frame τ} {o : F.Tables} {p : H.Tables} {r : ℕ}

variable {s : F.Solvable σ₁ N r o V} {t : H.Solvable σ₂ U r p W}
    {Z I : Fin r → MvPowerSeries (Fin r) ℝ} {hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0}
    {D : ∀ M, Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}
    {X Y : Family → MvPowerSeries (Fin r) ℝ} {w b : Wide} {l : ℕ}
    {C : Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}
    (a : Match s t hz I D X Y w l C)

open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)
open Separated (along speed)
open Magnetic.Germ (specialize)
open scoped Matrix

open Module
open Magnetic (Direction realRow)
open Magnetic.Print (scaled)
open Change (array)

variable {ρ K β : ℝ}
    (R : Response (Fin r → ℝ) (cost F H) (cost_nonneg F H) (measurable_cost F H)
      (base F H o p) 0 w.val ρ K) (hw : 0 < w.val)

    (hβ : 0 < β) (hb : β ≤ 1)
    {g : Table.Map F.Tone → Fin r → ℝ}

local notation "P₀" => Joint.probe H s b w g
local notation "N₀" => Joint.increment H s b w l
local notation "e₀" => Pi.basisFun ℝ (Fin r)

include a in
set_option maxHeartbeats 1400000 in
theorem Match.evaluate (hs : w.val ≤ 1/10) (hv : b.val = w.val*β) (hbu : b.val < w.val)
    (hflat : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (Z i)) = 0)
    (hX : ∀ (v : Wide) i, MvPowerSeries.constantCoeff (scaled F X v.val i) = F.slice o v.width i)
    (hY : ∀ (v : Wide) i, MvPowerSeries.constantCoeff (scaled H Y v.val i) = H.slice p v.width i)
    (hC : AnalyticAt ℝ C (base F H o p w.val)) (hR : R.map = Joint.field s t w C)
    (hg : AnalyticAt ℝ g (F.slice o w.width)) (hr : Reads Z o X w g)
    (L : ∀ M, Matrix (Fin r) (Fin r) (Separated.Quotient Z M))
    (hL : (L 1).map (Separated.residue hz) = 1)
    (hI : ∀ M n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
      (along hn ψ).mapMatrix (L M) *ᵥ speed ψ = fun i => Measured.euler n (specialize ψ (I i))) :
    ∃ J : (Fin r → ℝ) ≃L[ℝ] Fin r → ℝ,
      (fderiv ℝ g (F.slice o w.width)).comp (s.flow b.val w.val (F.slice o b.width)) =
        J.toContinuousLinearMap ∧
      ∃ (hp : AnalyticAt ℝ P₀ (base F H o p (w.val*β)))
        (hj : P₀ (base F H o p (w.val*β)) = J.toContinuousLinearMap)
        (q : ∀ M, Direction.Evaluation (Magnetic.insertion (R.rescale hw) e₀ hβ hb hp hj) Z M hz),
        (∀ M i, (q M).value 0 (Table.eval i) =
          reduce Z M (Sum.elim (scaled F X b.val) (scaled H Y b.val) i)) ∧
        ∀ M, ∃ T : Letter.Period.Metric.Change (Fin r) (Separated.Quotient Z M),
          T.val.map (Separated.residue hz) = 1 ∧
          (∀ i j, Letter.Period.Metric.feedback T (D M) i j = (q M).value 0 (realRow e₀ J P₀ N₀ i j)) ∧
          ∀ n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
            (along hn ψ).mapMatrix (T.val * L M) *ᵥ speed ψ = speed ψ := by
  have h₁ : 0 < b.val := hv.symm ▸ mul_pos hw hβ
  obtain ⟨J,hJ,h₀⟩ := detect hz hflat h₁ hbu hs hX a.first a.left a.fixed
    (L 1) hL (hI 1 1 le_rfl) hg hr
  have ha : AnalyticAt ℝ P₀ (base F H o p (w.val*β)) := by
    rw [← hv]
    exact probe_analytic H p s hbu hg
  have hj : P₀ (base F H o p (w.val*β)) = J.toContinuousLinearMap := by
    rw [← hv,Joint.probe_base H p s hbu.le,hJ]
  choose q hq using fun M =>
    a.one R hw hβ hb hs hv hbu hX hY hC hR hg hr ha hj M (h₀ M) (hI M)
  exact ⟨J,hJ,ha,hj,q,fun M => (hq M).1,fun M => (hq M).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

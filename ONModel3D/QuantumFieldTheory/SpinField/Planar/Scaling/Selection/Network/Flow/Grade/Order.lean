module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Velocity

/-! At each order recover both the period equation and the weighted magnetic readings from the original detector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Joint Joint.Arc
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

variable {ρ K β ρ' K' : ℝ} (T : Gain H p) (d : Reading T t.response)
    (R : Response (Fin r → ℝ) (cost F H) (cost_nonneg F H) (measurable_cost F H)
      (Joint.base F H o p) 0 w.val ρ K)
    (S : Response (Fin r → ℝ) (cost F H) (cost_nonneg F H) (measurable_cost F H)
      (Joint.base F H o T.sheet) 0 w.val ρ' K')
    (hw : 0 < w.val)
    {J : (Fin r → ℝ) ≃L[ℝ] Fin r → ℝ}
    (hβ : 0 < β) (hb : β ≤ 1)
    {g : Table.Map F.Tone → Fin r → ℝ}

variable (hS : ∀ u v, 0 ≤ u → u < v → v ≤ w.val →
    ∀ x ∈ Metric.ball (Joint.base F H o T.sheet u) ρ', ∀ g,
      T.project F (S.map u v x g) = R.map u v (T.project F x) g)

local notation "P₀" => Joint.probe H s b w g
local notation "N₀" => Joint.increment H s b w l
local notation "e₀" => Pi.basisFun ℝ (Fin r)

include d hS in
set_option maxHeartbeats 2200000 in
theorem one_order (hs : w.val ≤ 1/10) (hv : b.val = w.val*β) (hbu : b.val < w.val)
    (hX : ∀ (v : Wide) i, MvPowerSeries.constantCoeff (scaled F X v.val i) = F.slice o v.width i)
    (hY : ∀ (v : Wide) i, MvPowerSeries.constantCoeff (scaled H Y v.val i) = H.slice p v.width i)
    (hC : AnalyticAt ℝ C (Joint.base F H o p w.val)) (hR : R.map = Joint.field s t w C)
    (hg : AnalyticAt ℝ g (F.slice o w.width)) (hr : Joint.Arc.Reads Z o X w g)
    (hp : AnalyticAt ℝ P₀ (Joint.base F H o p (w.val*β)))
    (hj : P₀ (Joint.base F H o p (w.val*β)) = J.toContinuousLinearMap)
    (M : ℕ) {L : Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}
    (h₀ : ∀ i j, J (Pi.single j 1) i = (((a.first M)⁻¹).val.map (Separated.residue hz)) i j)
    (hI : ∀ n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
      (along hn ψ).mapMatrix L *ᵥ speed ψ = fun i => Measured.euler n (specialize ψ (I i))) :
    ∃ q : Direction.Evaluation (Magnetic.insertion (S.rescale hw) e₀ hβ hb (T.detector hp) (T.detector_base hj)) Z M hz,
      Magnetic.Recovery.Full.ByChart F H o T.sheet b.val Z M (q.value 0) ∧
      (∀ i, q.value 0 (Table.eval i) =
        reduce Z M (Sum.elim (scaled F X b.val) (scaled H (T.raised Y) b.val) i)) ∧
      ∃ U : Letter.Period.Metric.Change (Fin r) (Separated.Quotient Z M),
        U.val.map (Separated.residue hz) = 1 ∧
        (∀ i j, Letter.Period.Metric.feedback U (D M) i j = q.value 0 (realRow e₀ J (P₀ ∘ T.project F) (N₀ ∘ T.project F) i j)) ∧
        ∀ n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
          (along hn ψ).mapMatrix (U.val * L) *ᵥ speed ψ = speed ψ := by
  have h₁ := available s hz hX (I := I) (fun n => ⟨_,a.left n⟩) M
  have h₂ := d.available hz hY (I := I) (fun n => ⟨_,a.right n⟩) M
  obtain ⟨z,ht⟩ := stair S hw e₀ hβ hb (T.detector hp) (T.detector_base hj) hz M hs hX
    (T.constant_raised hY) h₁ h₂
  have hcpt := T.compatible R S hw e₀ hβ hb hp hj hS
  let y := hcpt.push z
  have ht₀ := projected T hβ hb hcpt z ht 0
  rw [band_base,← hv] at ht₀
  have ho : y.table 0 0 = Joint.base F H o p (w.val*β) :=
    (y.center 0).trans (Magnetic.insertion_zero (R.rescale hw) e₀ hβ hb hp hj)
  rw [← hv] at ho
  obtain ⟨ha,hc,hd⟩ := a.narrow hbu.le hC M (y.analytic 0) ho ht₀
  have hn := Joint.increment_analytic H p s l hbu.le
  have hsp (n : ℕ) := a.velocity (n := n) (show 0 < b.val by rw [hv]; exact mul_pos hw hβ)
    hbu hs hg hr (y.analytic 0) ho ht₀ (L := L)
  rw [hv] at ha hc hn
  rw [hv]
  have ho' : z.table 0 0 = Joint.base F H o T.sheet (w.val*β) :=
    (z.center 0).trans (Magnetic.insertion_zero (S.rescale hw) e₀ hβ hb
      (T.detector hp) (T.detector_base hj))
  refine Gain.register T R hw e₀ hβ hb hp hj (a.first M) hcpt z ho' hz ht hs hR
    (a.left M) (a.right M) ha hc hn hd ?_ hI ?_
  · intro i j
    rw [coordinates]
    exact h₀ i j
  exact fun n h ψ => hsp n h ψ (hI n h ψ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

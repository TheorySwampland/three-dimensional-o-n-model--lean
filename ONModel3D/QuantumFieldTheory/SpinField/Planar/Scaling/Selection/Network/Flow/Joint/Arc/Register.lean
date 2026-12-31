module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Speed

/-! Evaluate the normalized field from the two unnormalized
velocity equations and the measured change of coordinates. The
very same evaluation reads all entries and the feedback. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Module Filter
open Letter.Period Letter.Period.Magnetic
open Direction (width width_le width_lt width_pos Representative)
open Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open scoped Topology

variable {κ τ : Type} {F : Frame κ} {H : Frame τ} {o : F.Tables} {p : H.Tables}
    {r : ℕ} {ρ K β : ℝ} {w : Wide} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Response (Fin r → ℝ) (cost F H) (cost_nonneg F H) (measurable_cost F H)
      (base F H o p) 0 w.val ρ K) (hw : 0 < w.val)
    {P : Space F H → (Fin r → ℝ) →L[ℝ] E} {J : (Fin r → ℝ) ≃L[ℝ] E}
    (e : Basis (Fin r) ℝ E) (hβ : 0 < β) (hb : β ≤ 1)
    (hp : AnalyticAt ℝ P (base F H o p (w.val*β)))
    (hj : P (base F H o p (w.val*β)) = J.toContinuousLinearMap)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Nonempty τ]
    {σ₁ σ₂ : Type} [Fintype σ₁] [MeasurableSpace σ₁] [DiscreteMeasurableSpace σ₁]
    [Fintype σ₂] [MeasurableSpace σ₂] [DiscreteMeasurableSpace σ₂]
    {N : Tuning κ} {U : Tuning τ} {V W : Family → ℝ}
    (s : F.Solvable σ₁ N r o V) (t : H.Solvable σ₂ U r p W)
    {C : Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}

local notation "d" => Letter.Period.Magnetic.insertion (R.rescale hw) e hβ hb hp hj

open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)
open Letter.Period.Magnetic.Germ (specialize)
open Measured (euler)
open Separated (along speed)
open Change (array)
open scoped Matrix

variable {M : ℕ} {Z I : Fin r → MvPowerSeries (Fin r) ℝ}
    {X Y : Family → MvPowerSeries (Fin r) ℝ}
    (A : Letter.Period.Metric.Change (Fin r) (Separated.Quotient Z M))
    {B L D : Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}
    {Q : Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}

set_option maxHeartbeats 1900000 in
theorem register (z : Representative d)
    (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (ht : ∀ k i, z.value Z M k (Table.eval i) =
      reduce Z M (Sum.elim (scaled F X (band w hβ hb k).val) (scaled H Y (band w hβ hb k).val) i))
    (hs : w.val ≤ 1/10) (hR : R.map = Joint.field s t w C)
    (hA : Bare s Z I X M A.val) (hB : Bare t Z I Y M B)
    (hC : AnalyticAt ℝ (C ∘ widen F H (w.val*β) w.val ∘ z.table 0) 0)
    (hc : array Z M (C ∘ widen F H (w.val*β) w.val ∘ z.table 0) * A.val = B)
    (hQ : AnalyticAt ℝ Q (base F H o p (w.val*β)))
    (hn : array Z M (Q ∘ z.table 0) * A.val = A.val * D)
    (h₀ : ∀ i j, e.equivFunL (J (Pi.single j 1)) i = ((A⁻¹).val.map (Separated.residue hz)) i j)
    (hI : ∀ n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
      (along hn ψ).mapMatrix L *ᵥ speed ψ = fun i => euler n (specialize ψ (I i)))
    (hv : ∀ n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
      (along hn ψ).mapMatrix ((array Z M (forward e (P ∘ z.table 0)) * A.val) * L) *ᵥ speed ψ =
        speed ψ) :
    ∃ q : Direction.Evaluation d Z M hz,
      (∀ i, q.value 0 (Table.eval i) =
        reduce Z M (Sum.elim (scaled F X (w.val*β)) (scaled H Y (w.val*β)) i)) ∧
      ∃ U : Letter.Period.Metric.Change (Fin r) (Separated.Quotient Z M),
        U.val.map (Separated.residue hz) = 1 ∧
        (∀ i j, Letter.Period.Metric.feedback U D i j = q.value 0 (realRow e J P Q i j)) ∧
        ∀ n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
          (along hn ψ).mapMatrix (U.val * L) *ᵥ speed ψ = speed ψ := by
  have ho := z.center 0
  rw [insertion_zero] at ho
  have ha := hp.comp_of_eq (z.analytic 0) ho
  have hj' : (P ∘ z.table 0) 0 = J.toContinuousLinearMap := by rw [Function.comp_apply,ho,hj]
  have hm : z.Motion Table.eval Z M := by
    refine action R hw e hβ hb hp hj s t z hz ht hs hR hA hB hC ?_
    intro n h ψ
    have he := sources e ha hj' Z M A (along h ψ) hC hc (speed ψ) (L := L) (hv n h ψ)
    rw [hI n h ψ] at he
    exact he
  have he : ∀ x : Space F H, (∀ i, Table.eval i x = 0) → x = 0 :=
    fun _ h => Table.ext h
  refine ⟨z.evaluation hz he hm,?_,detector e Z M ha hj' * A,
    detector_base e ha hj' Z M A hz h₀,?_,hv⟩
  · intro i
    have h := ht 0 i
    rw [band_base] at h
    exact h
  · intro i j
    exact feedback e ha hj' Z M A (hQ.comp_of_eq (z.analytic _) ho) hn i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Joint

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Register

/-! The ordinary period equation and the high magnetic readings share the same stationary jet evaluation. The detector is applied only after projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Filter Module Joint Joint.Arc
open Letter.Period Letter.Period.Magnetic
open Direction (width width_le)
open scoped Topology

variable {κ τ : Type} {F : Frame κ} {H : Frame τ} {o : F.Tables} {p : H.Tables}
    (t : Gain H p) {r : ℕ} {ρ K ρ' K' β : ℝ} {w : Wide} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Response (Fin r → ℝ) (cost F H) (cost_nonneg F H) (measurable_cost F H)
      (Joint.base F H o p) 0 w.val ρ K)
    (S : Response (Fin r → ℝ) (cost F H) (cost_nonneg F H) (measurable_cost F H)
      (Joint.base F H o t.sheet) 0 w.val ρ' K') (hw : 0 < w.val)
    {P : Space F H → (Fin r → ℝ) →L[ℝ] E} {J : (Fin r → ℝ) ≃L[ℝ] E}
    (e : Basis (Fin r) ℝ E) (hβ : 0 < β) (hb : β ≤ 1)
    (hp : AnalyticAt ℝ P (Joint.base F H o p (w.val*β)))
    (hj : P (Joint.base F H o p (w.val*β)) = J.toContinuousLinearMap)

open Direction (Representative)
open Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open Magnetic.Germ (sample)

local notation "ordinary" => Letter.Period.Magnetic.insertion (R.rescale hw) e hβ hb hp hj
variable {Z I : Fin r → MvPowerSeries (Fin r) ℝ} {M : ℕ}
    {X Y : Family → MvPowerSeries (Fin r) ℝ}
    {d₀ : Direction (Fin r) (Space F H)}

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Nonempty τ]
    {σ₁ σ₂ : Type} [Fintype σ₁] [MeasurableSpace σ₁] [DiscreteMeasurableSpace σ₁]
    [Fintype σ₂] [MeasurableSpace σ₂] [DiscreteMeasurableSpace σ₂]
    {N : Tuning κ} {U : Tuning τ} {V W : Family → ℝ}
    {s : F.Solvable σ₁ N r o V} {q : H.Solvable σ₂ U r p W}
    {C : Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}

open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)
open Measured (euler)
open Separated (along speed)
open Joint.Change (array)
open scoped Matrix

variable (A : Letter.Period.Metric.Change (Fin r) (Separated.Quotient Z M))
    {B L D : Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}
    {Q : Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}


omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Nonempty τ] in
private theorem carried_value {D D' : Direction (Fin r) (Space F H)}
    {T : Space F H →L[ℝ] Space F H}
    (ha : Compatible D D' T) (g : Representative D)
    (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (he : ∀ x : Space F H, (∀ i, Table.eval i x = 0) → x = 0)
    (hm : (ha.push g).Motion Table.eval Z M) :
    (ha.evaluation g hz he hm).value 0 = g.value Z M 0 := rfl

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Nonempty τ] in
private theorem pulled_table {D D' : Direction (Fin r) (Space F H)}
    {T : Space F H →L[ℝ] Space F H}
    (ha : Compatible D D' T) (g : Representative D) :
    (ha.push g).table 0 = T ∘ g.table 0 := rfl

set_option maxHeartbeats 4200000 in
private theorem projected_motion (j₀ : Representative ordinary)
    (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (ht : ∀ k i, j₀.value Z M k (Table.eval i) = reduce Z M
      (Sum.elim (scaled F X (Joint.Arc.band w hβ hb k).val) (scaled H Y (Joint.Arc.band w hβ hb k).val) i))
    (hs : w.val ≤ 1/10) (hR : R.map = Joint.field s q w C)
    (hA : Bare s Z I X M A.val) (hB : Bare q Z I Y M B)
    (hC : AnalyticAt ℝ (C ∘ widen F H (w.val*β) w.val ∘ j₀.table 0) 0)
    (hc : array Z M (C ∘ widen F H (w.val*β) w.val ∘ j₀.table 0) * A.val = B)
    (hI : ∀ n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
      (along hn ψ).mapMatrix L *ᵥ speed ψ = fun i => euler n (Magnetic.Germ.specialize ψ (I i)))
    (hv : ∀ n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
      (along hn ψ).mapMatrix ((array Z M (forward e (P ∘ j₀.table 0)) * A.val) * L) *ᵥ speed ψ =
        speed ψ) :
    j₀.Motion Table.eval Z M := by
  have ho := (j₀.center 0).trans (Magnetic.insertion_zero (R.rescale hw) e hβ hb hp hj)
  have ha := hp.comp_of_eq (j₀.analytic 0) ho
  have hj' : (P ∘ j₀.table 0) 0 = J.toContinuousLinearMap := by rw [Function.comp_apply,ho,hj]
  refine Joint.Arc.action R hw e hβ hb hp hj s q j₀ hz ht hs hR hA hB hC ?_
  intro n h ψ
  have he := sources e ha hj' Z M A (along h ψ) hC hc (speed ψ) (L := L) (hv n h ψ)
  rw [hI n h ψ] at he
  exact he

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Nonempty τ] in
set_option maxHeartbeats 1800000 in
private theorem lift_register {d₁ d₂ : Direction (Fin r) (Space F H)}
    (a₁ : Compatible d₁ d₂ (t.project F)) (z₁ : Representative d₁)
    (ho : (a₁.push z₁).table 0 0 = Joint.base F H o p (w.val*β))
    (ho' : z₁.table 0 0 = Joint.base F H o t.sheet (w.val*β))
    (hp₁ : AnalyticAt ℝ P (Joint.base F H o p (w.val*β)))
    (hj₁ : P (Joint.base F H o p (w.val*β)) = J.toContinuousLinearMap)
    (hm : (a₁.push z₁).Motion Table.eval Z M)
    (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (ht : ∀ k i, z₁.value Z M k (Table.eval i) = reduce Z M
      (Sum.elim (scaled F X (Joint.Arc.band w hβ hb k).val) (scaled H (t.raised Y) (Joint.Arc.band w hβ hb k).val) i))
    (hQ : AnalyticAt ℝ Q (Joint.base F H o p (w.val*β)))
    (hn : array Z M (Q ∘ (a₁.push z₁).table 0) * A.val = A.val * D)
    (h₀ : ∀ i j, e.equivFunL (J (Pi.single j 1)) i = ((A⁻¹).val.map (Separated.residue hz)) i j)
    (hv : ∀ n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
      (along hn ψ).mapMatrix ((array Z M (forward e (P ∘ (a₁.push z₁).table 0)) * A.val) * L) *ᵥ speed ψ =
        speed ψ) :
    ∃ d : Direction.Evaluation d₁ Z M hz,
      Magnetic.Recovery.Full.ByChart F H o t.sheet (w.val*β) Z M (d.value 0) ∧
      (∀ i, d.value 0 (Table.eval i) =
        reduce Z M (Sum.elim (scaled F X (w.val*β)) (scaled H (t.raised Y) (w.val*β)) i)) ∧
      ∃ U : Letter.Period.Metric.Change (Fin r) (Separated.Quotient Z M),
        U.val.map (Separated.residue hz) = 1 ∧
        (∀ i j, Letter.Period.Metric.feedback U D i j = d.value 0
          (realRow e J (P ∘ t.project F) (Q ∘ t.project F) i j)) ∧
        ∀ n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
          (along hn ψ).mapMatrix (U.val * L) *ᵥ speed ψ = speed ψ := by
  have ha := hp₁.comp_of_eq ((a₁.push z₁).analytic 0) ho
  have hj' : (P ∘ (a₁.push z₁).table 0) 0 = J.toContinuousLinearMap := by rw [Function.comp_apply,ho,hj₁]
  have he : ∀ x : Space F H, (∀ i, Table.eval i x = 0) → x = 0 :=
    fun _ h => Table.ext h
  refine ⟨a₁.evaluation z₁ hz he hm,?_,?_,Joint.Arc.detector e Z M ha hj' * A,
    Joint.Arc.detector_base e ha hj' Z M A hz h₀,?_,hv⟩
  · rw [carried_value]
    refine ⟨z₁.table 0,z₁.analytic 0,?_,?_⟩
    · exact ho'
    intro f _
    simp only [Representative.value,sample]
  · intro i
    rw [carried_value]
    have h := ht 0 i
    rw [band_base] at h
    exact h
  · intro i j
    rw [carried_value]
    refine (Joint.Arc.feedback e ha hj' Z M A (hQ.comp_of_eq ((a₁.push z₁).analytic _) ho) hn i j).trans ?_
    simp only [pulled_table,Representative.value,realRow,Function.comp_def,sample]

include hw hp hj in
set_option maxHeartbeats 1600000 in
theorem register (a : Compatible d₀ ordinary (t.project F)) (z : Representative d₀)
    (ho' : z.table 0 0 = Joint.base F H o t.sheet (w.val*β))
    (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (ht : ∀ k i, z.value Z M k (Table.eval i) = reduce Z M
      (Sum.elim (scaled F X (Joint.Arc.band w hβ hb k).val) (scaled H (t.raised Y) (Joint.Arc.band w hβ hb k).val) i))
    (hs : w.val ≤ 1/10) (hR : R.map = Joint.field s q w C)
    (hA : Bare s Z I X M A.val) (hB : Bare q Z I Y M B)
    (hC : AnalyticAt ℝ (C ∘ widen F H (w.val*β) w.val ∘ (a.push z).table 0) 0)
    (hc : array Z M (C ∘ widen F H (w.val*β) w.val ∘ (a.push z).table 0) * A.val = B)
    (hQ : AnalyticAt ℝ Q (Joint.base F H o p (w.val*β)))
    (hn : array Z M (Q ∘ (a.push z).table 0) * A.val = A.val * D)
    (h₀ : ∀ i j, e.equivFunL (J (Pi.single j 1)) i = ((A⁻¹).val.map (Separated.residue hz)) i j)
    (hI : ∀ n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
      (along hn ψ).mapMatrix L *ᵥ speed ψ = fun i => euler n (Magnetic.Germ.specialize ψ (I i)))
    (hv : ∀ n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
      (along hn ψ).mapMatrix ((array Z M (forward e (P ∘ (a.push z).table 0)) * A.val) * L) *ᵥ speed ψ =
        speed ψ) :
    ∃ d : Direction.Evaluation d₀ Z M hz,
      Magnetic.Recovery.Full.ByChart F H o t.sheet (w.val*β) Z M (d.value 0) ∧
      (∀ i, d.value 0 (Table.eval i) =
        reduce Z M (Sum.elim (scaled F X (w.val*β)) (scaled H (t.raised Y) (w.val*β)) i)) ∧
      ∃ U : Letter.Period.Metric.Change (Fin r) (Separated.Quotient Z M),
        U.val.map (Separated.residue hz) = 1 ∧
        (∀ i j, Letter.Period.Metric.feedback U D i j = d.value 0
          (realRow e J (P ∘ t.project F) (Q ∘ t.project F) i j)) ∧
        ∀ n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
          (along hn ψ).mapMatrix (U.val * L) *ᵥ speed ψ = speed ψ := by
  have ho : (a.push z).table 0 0 = Joint.base F H o p (w.val*β) :=
    ((a.push z).center 0).trans (Magnetic.insertion_zero (R.rescale hw) e hβ hb hp hj)
  have hm := projected_motion (s := s) (q := q) (w := w) (C := C) (B := B)
    (X := X) (Y := Y) (I := I) (Z := Z) (L := L) (M := M)
    R hw e hβ hb hp hj A (a.push z) hz (projected t (X := X) (Y := Y) (Z := Z) (M := M) (w := w) hβ hb a z ht) hs hR hA hB hC hc hI hv
  exact lift_register (w := w) (Z := Z) (M := M) (X := X) (Y := Y) (P := P) (d₁ := d₀) (d₂ := ordinary)
    (Q := Q) (D := D) (L := L) t e hβ hb A a z ho ho' hp hj hm hz ht hQ hn h₀ hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end

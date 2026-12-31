module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Velocity

/-! Assemble the entry tests and the period feedback at one
cutoff on the same normalized representative. -/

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
    {J : (Fin r → ℝ) ≃L[ℝ] Fin r → ℝ}
    (hβ : 0 < β) (hb : β ≤ 1)
    {g : Table.Map F.Tone → Fin r → ℝ}

local notation "P₀" => Joint.probe H s b w g
local notation "N₀" => Joint.increment H s b w l
local notation "e₀" => Pi.basisFun ℝ (Fin r)

set_option maxHeartbeats 1800000 in
theorem Match.one (hs : w.val ≤ 1/10) (hv : b.val = w.val*β) (hbu : b.val < w.val)
    (hX : ∀ (v : Wide) i, MvPowerSeries.constantCoeff (scaled F X v.val i) = F.slice o v.width i)
    (hY : ∀ (v : Wide) i, MvPowerSeries.constantCoeff (scaled H Y v.val i) = H.slice p v.width i)
    (hC : AnalyticAt ℝ C (base F H o p w.val)) (hR : R.map = Joint.field s t w C)
    (hg : AnalyticAt ℝ g (F.slice o w.width)) (hr : Reads Z o X w g)
    (hp : AnalyticAt ℝ P₀ (base F H o p (w.val*β)))
    (hj : P₀ (base F H o p (w.val*β)) = J.toContinuousLinearMap)
    (M : ℕ) {L : Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}
    (h₀ : ∀ i j, J (Pi.single j 1) i = (((a.first M)⁻¹).val.map (Separated.residue hz)) i j)
    (hI : ∀ n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
      (along hn ψ).mapMatrix L *ᵥ speed ψ = fun i => Measured.euler n (specialize ψ (I i))) :
    ∃ q : Direction.Evaluation (Magnetic.insertion (R.rescale hw) e₀ hβ hb hp hj) Z M hz,
      (∀ i, q.value 0 (Table.eval i) =
        reduce Z M (Sum.elim (scaled F X b.val) (scaled H Y b.val) i)) ∧
      ∃ T : Letter.Period.Metric.Change (Fin r) (Separated.Quotient Z M),
        T.val.map (Separated.residue hz) = 1 ∧
        (∀ i j, Letter.Period.Metric.feedback T (D M) i j = q.value 0 (realRow e₀ J P₀ N₀ i j)) ∧
        ∀ n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
          (along hn ψ).mapMatrix (T.val * L) *ᵥ speed ψ = speed ψ := by
  have h₁ := available s hz hX (I := I) (fun n => ⟨_,a.left n⟩) M
  have h₂ := available t hz hY (I := I) (fun n => ⟨_,a.right n⟩) M
  obtain ⟨z,ht⟩ := stair R hw e₀ hβ hb hp hj hz M hs hX hY h₁ h₂
  have ht₀ := ht 0
  rw [band_base,← hv] at ht₀
  have ho := z.center 0
  rw [Magnetic.insertion_zero,← hv] at ho
  obtain ⟨ha,hc,hd⟩ := a.narrow hbu.le hC M (z.analytic 0) ho ht₀
  have hn := Joint.increment_analytic H p s l hbu.le
  have hsp (n : ℕ) := a.velocity (n := n) (show 0 < b.val by rw [hv]; exact mul_pos hw hβ)
    hbu hs hg hr (z.analytic 0) ho ht₀ (L := L)
  rw [hv] at ha hc hn
  rw [hv]
  refine register R hw e₀ hβ hb hp hj s t (a.first M) z hz ht hs hR
    (a.left M) (a.right M) ha hc hn hd ?_ hI ?_
  · intro i j
    rw [coordinates]
    exact h₀ i j
  exact fun n h ψ => hsp n h ψ (hI n h ψ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

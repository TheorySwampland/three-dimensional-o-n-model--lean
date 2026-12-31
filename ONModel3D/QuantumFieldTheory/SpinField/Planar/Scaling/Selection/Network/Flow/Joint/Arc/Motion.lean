module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Array

/-! A normalized insertion suffices on measured speeds. No
matrix equality between velocities away from the stationary
arc is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period Reference Filter
open Magnetic.Germ (specialize sample sample_sum sample_mul formal)
open Magnetic.Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Measured Module
open Separated (along speed)
open Change (array array_read)
open scoped Matrix Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)

theorem row_mul {L : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    {B : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ}
    (hL : AnalyticAt ℝ L 0) (hB : AnalyticAt ℝ B 0) (i : ι) :
    sample Z M (fun z => L z (B z (Pi.single i 1))) =
      ∑ j, sample Z M (fun z => L z (Pi.single j 1)) * array Z M B j i := by
  let y (z) := B z (Pi.single i 1)
  have hy : AnalyticAt ℝ y 0 := analytic_apply hB analyticAt_const
  have he (z) : L z (B z (Pi.single i 1)) = ∑ j, L z (Pi.single j 1) * y z j := by
    have hr : y z = ∑ j, y z j • (Pi.single j (1:ℝ) : ι → ℝ) := by
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    change L z (y z) = _
    conv_lhs => rw [hr,map_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [map_smul,smul_eq_mul,mul_comm])
  have h (j : ι) : AnalyticAt ℝ (fun z => L z (Pi.single j 1)) 0 :=
    analytic_apply hL analyticAt_const
  have hg (j : ι) : AnalyticAt ℝ (fun z => y z j) 0 :=
    Slot.Grid.index_analytic hy j
  simp only [he]
  rw [sample_sum Z M (g := fun j z => L z (Pi.single j 1) * y z j)
    (fun j => (h j).mul (hg j))]
  exact Finset.sum_congr rfl fun j _ =>
    (sample_mul Z M (h j) (hg j)).trans (congrArg (_ * ·) (array_read Z M B j i).symm)

variable {M} {n r : ℕ} {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    {s : F.Solvable τ N r o V} {X : Family → MvPowerSeries (Fin r) ℝ}
    {Z₀ I : Fin r → MvPowerSeries (Fin r) ℝ}
    {W : Matrix (Fin r) (Fin r) (Separated.Quotient Z₀ M)}
    {η β : Wide} {x : (Fin r → ℝ) → Table.Map F.Tone}

set_option maxHeartbeats 900000 in
theorem Bare.motion (h : Bare s Z₀ I X M W) (hz : ∀ i, constantCoeff (Z₀ i) = 0)
    (hη : 0 < η.val) (hβ : η.val < β.val) (hw : β.val ≤ 1/10)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o η.width)
    (ht : ∀ t, sample Z₀ M (fun z => x z t) = reduce Z₀ M (scaled F X η.val t))
    (t : F.Tone) (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z₀ M →ₐ[ℝ] RealJet n)
    {B : (Fin r → ℝ) → (Fin r → ℝ) →L[ℝ] Fin r → ℝ} (hB : AnalyticAt ℝ B 0)
    (hb : (along hn ψ).mapMatrix (array Z₀ M B) *ᵥ speed ψ =
      (along hn ψ).mapMatrix W *ᵥ fun i => Measured.euler n (specialize ψ (I i)))
    {f : Fin r → (Fin r → ℝ) → ℝ} (hf : ∀ i, f i =ᶠ[𝓝 0] fun z =>
      s.flow η.val β.val (x z) (B z (Pi.single i 1)) t) :
    Measured.euler n (specialize ψ (scaled F X β.val t)) =
      ∑ i, along hn ψ (sample Z₀ M (f i)) * speed ψ i := by
  rw [h.euler hz hη hβ hw hx h₀ ht t hn ψ,← hb]
  let L (z) := (Table.eval t).comp (s.flow η.val β.val (x z))
  have hL : AnalyticAt ℝ L 0 := Chart.analytic_comp analyticAt_const
    ((flow_analytic s hβ).comp_of_eq hx h₀)
  let p i := sample Z₀ M (f i)
  let q i := sample Z₀ M (fun z => L z (Pi.single i 1))
  have he (i) : p i = ∑ j, q j * array Z₀ M B j i :=
    (Slot.Grid.congr Z₀ M (hf i)).trans (row_mul Z₀ M hL hB i)
  have hr := Letter.Period.Mark.row (along hn ψ) (ι := Fin r)
    (B := Separated.Quotient Z₀ M) (Y := Jet ℂ n) (A := array Z₀ M B)
    (u := p) (w := q) he (speed ψ)
  exact hr.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

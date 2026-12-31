module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Isomorphism

/-! The first-order stationary axes give an invertible detector
before construction of the normalized joint insertion. Its
inverse is the common real reduction of the marked columns. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period Reference
open Magnetic.Germ (specialize sample)
open Magnetic.Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Measured Module
open Separated (along speed)
open Filter
open scoped Matrix Topology

open Change (array array_read)
open Magnetic.Germ (variation formal)
variable {M n : ℕ}
variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    {s : F.Solvable τ N r o V}
    {Z I : Fin r → MvPowerSeries (Fin r) ℝ} {X : Family → MvPowerSeries (Fin r) ℝ}
    {W : Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}
    {η β : Wide} {x : (Fin r → ℝ) → Table.Map F.Tone}

open Letter.Period.Magnetic (Direction)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue_read)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem at_width (hz : ∀ i, constantCoeff (Z i) = 0)
    (hX : ∀ (v : Wide) i, constantCoeff (scaled F X v.val i) = F.slice o v.width i)
    (ht : Tabulated Z M F X) (hη : 0 < η.val) (hu : η.val ≤ 1/10) :
    Realized Z M (scaled F X η.val) (F.slice o η.width) := by
  let d : Direction (Fin r) (Table.Map F.Tone) :=
    ⟨fun _ => F.slice o η.width,fun _ => ContinuousLinearMap.id ℝ _,
      fun _ _ _ => 0,fun _ => rfl,fun _ _ => analyticAt_const,
      fun _ _ => Eventually.of_forall fun _ => rfl⟩
  let T i := reduce Z M (scaled F X η.val i)
  have hc (k : ℕ) (i) : Separated.residue hz (T i) = d.point k i := by
    unfold T
    rw [reduce,AlgHom.comp_apply,Separated.residue_project,residue_read]
    exact hX η i
  obtain ⟨y,hy⟩ := Direction.reconstruct d hz (fun _ => T) hc (fun _ => ht η hη hu)
    (fun _ _ _ h => h)
  exact ⟨y.table 0,y.analytic 0,y.center 0,hy 0⟩

set_option maxHeartbeats 1300000 in
theorem detect (hz : ∀ i, constantCoeff (Z i) = 0)
    (hflat : ∀ i j, constantCoeff (pderiv j (Z i)) = 0)
    (hη : 0 < η.val) (hβ : η.val < β.val) (hw : β.val ≤ 1/10)
    (hX : ∀ (v : Wide) i, constantCoeff (scaled F X v.val i) = F.slice o v.width i)
    (A : ∀ M, Letter.Period.Metric.Change (Fin r) (Separated.Quotient Z M))
    (hA : ∀ M, Bare s Z I X M (A M).val)
    (hbase : ∀ M, (A M).val.map (Separated.residue hz) = (A 1).val.map (Separated.residue hz))
    (L : Matrix (Fin r) (Fin r) (Separated.Quotient Z 1))
    (hL : L.map (Separated.residue hz) = 1)
    (hI : ∀ ψ : QuotientRing (Fin r) Z 1 →ₐ[ℝ] RealJet 1,
      (along le_rfl ψ).mapMatrix L *ᵥ speed ψ = fun i => Measured.euler 1 (specialize ψ (I i)))
    {D : Table.Map F.Tone → Fin r → ℝ}
    (hd : AnalyticAt ℝ D (F.slice o β.width)) (hD : Reads Z o X β D) :
    ∃ J : (Fin r → ℝ) ≃L[ℝ] Fin r → ℝ,
      (fderiv ℝ D (F.slice o β.width)).comp (s.flow η.val β.val (F.slice o η.width)) =
        J.toContinuousLinearMap ∧ ∀ M i j, J (Pi.single j 1) i =
          (((A M)⁻¹).val.map (Separated.residue hz)) i j := by
  have ht := available s hz hX (I := I) (fun m => ⟨_,hA m⟩) 1
  obtain ⟨x,hx,h₀,hs⟩ := at_width hz hX ht hη (hβ.le.trans hw)
  have hv := at_origin hz hflat (probeAt s η β D ∘ x) (A 1) L hL
    (fun ψ => (hA 1).tracks hz hη hβ hw hx h₀ hs hd hD le_rfl ψ (hI ψ))
  rw [Function.comp_apply,h₀,probe_base s D hβ.le] at hv
  obtain ⟨J,hJ⟩ := invertible hz _ (A 1) hv
  refine ⟨J,hJ,fun m i j => ?_⟩
  let ρ (m : ℕ) := (Separated.residue (M := m) hz).toRingHom
  have hu (m) : ((A m)⁻¹).val.map (ρ m) * (A 1).val.map (ρ 1) = 1 := by
    rw [show (A 1).val.map (ρ 1) = (A m).val.map (ρ m) from (hbase m).symm]
    change (ρ m).mapMatrix ((A m)⁻¹).val * (ρ m).mapMatrix (A m).val = 1
    rw [← map_mul,Units.inv_mul,map_one]
  have hh : (A 1).val.map (ρ 1) * ((A 1)⁻¹).val.map (ρ 1) = 1 := by
    change (ρ 1).mapMatrix (A 1).val * (ρ 1).mapMatrix ((A 1)⁻¹).val = 1
    rw [← map_mul,Units.mul_inv,map_one]
  have he := left_inv_eq_right_inv (hu m) hh
  rw [hJ] at hv
  exact (hv i j).trans (congrArg (fun M => M i j) he.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

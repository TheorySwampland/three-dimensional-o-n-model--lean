module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.GapBound

/-! A fixed component controls the labelled insertion bound throughout
the sequence. The covariance comparison uses the mesh at each row
and passes to the limit through the convergent grid masses. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction

open Critical MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open Decay.Flat (mesh)
open scoped Topology

variable {b : ℕ → Band} {u : ℕ → ℕ} {P : FieldLaw 2}

private theorem source (β : Band) : LatticeSourceEstimate (XY.freeState β) 0 := by
  have hb := (in_band β.property).1
  have hu := uniqueIsotropic_two hb
  have hij : (0 : Fin (2 : ℕ+)) ≠ 1 := by decide
  rw [XY.freeState_eq_isotropic hb.le hu]
  exact ((dyadicPairBound (N := 2) hij).isotropic hij hb hu).2.2.1

private noncomputable def field (β : Band) (j : ℕ) :=
  latticeField (N := 2) (varianceUnit _ (input β).positive.twoPoint_nonneg) (mesh j)

private theorem pair (hl : HasFieldLimit atTop (fun j => row (b j) (u j)) P)
    (f g : RealTest) :
    Tendsto (fun j => ∫ σ, field (b j) (u j) σ (componentTest 0 f) *
      field (b j) (u j) σ (componentTest 0 g) ∂(XY.freeState (b j)).toMeasure)
      atTop (𝓝 (windowPair P 0 f g)) := by
  have h := (hl.2 2 ![componentTest 0 f,componentTest 0 g]).2.2
  simp only [row, (isLatticeField _).mixedMoment_map] at h
  simpa only [field,mixedMoment,windowPair,Fin.prod_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one] using h

private theorem indexed (hl : HasFieldLimit atTop (fun j => row (b j) (u j)) P)
    {I : Type} [Fintype I] (l : I → Fin (2 : ℕ+)) (f : I → RealTest) :
    Tendsto (fun k => ∫ σ, ∏ j, field (b k) (u k) σ (componentTest (l j) (f j))
      ∂(XY.freeState (b k)).toMeasure)
      atTop (𝓝 (∫ ω, ∏ j, ω (componentTest (l j) (f j)) ∂P.toMeasure)) := by
  let e := (Fintype.equivFin I).symm
  have h := (hl.2 (Fintype.card I) (fun j => componentTest (l (e j)) (f (e j)))).2.2
  simp only [row, (isLatticeField _).mixedMoment_map] at h
  simpa only [field,mixedMoment,← Equiv.prod_comp e] using h

theorem charge (hl : HasFieldLimit atTop (fun j => row (b j) (u j)) P) :
    JointChargeMoments P 0 := by
  intro J inst dec l f g d _ hf hd
  let K (m : ℕ) (j k : J) :=
    ∫ σ, field (b m) (u m) σ (componentTest 0 (g j)) *
      field (b m) (u m) σ (componentTest 0 (g k)) ∂(XY.freeState (b m)).toMeasure
  exact le_of_tendsto_of_tendsto (indexed hl l f).abs
    (tendsto_offDiagonal d (K := K) (fun j k => pair hl (g j) (g k)))
    (Eventually.of_forall fun m => (source (b m)).grid
      (isLatticeField (varianceUnit _ (input (b m)).positive.twoPoint_nonneg))
        (mesh (u m)) l f g d hf hd)

theorem windowEstimate (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun j => row (b j) (u j)) P) :
    WindowEstimate P 0 gridDecayConstant := by
  intro f g hf hp hfm hgm r hr hsep
  have ha := Decay.Flat.mesh_vanishing hu
  have hm := ((tendsto_gridMass ha f).mul (tendsto_gridMass ha g)).const_mul
    (gridDecayConstant * (r⁻¹ ^ 3 + r⁻¹))
  rw [hfm,hgm,mul_one,mul_one] at hm
  refine le_of_tendsto_of_tendsto (pair hl f g) hm (Eventually.of_forall fun j => ?_)
  have hi := input (b j)
  exact grid_pair_le hi.reflected hi.symmetric
    (isLatticeField (varianceUnit _ hi.positive.twoPoint_nonneg)) (mesh (u j)) 0 hf hp hr hsep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction

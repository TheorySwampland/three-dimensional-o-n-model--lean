module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Insertion

/-! A common joint reconstruction for the non-dyadic box sequence.
The fixed planar component supplies the insertion estimate at every
temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction

open Critical Critical.Interaction Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Length (Band input)
open Length.Newton.Reconstruction (Joint source)
open QFTInfra.WightmanAxiom
open scoped Topology

variable {b : ℕ → Band} {u : ℕ → Spacing} {P : FieldLaw 2} {M : MomentFamily 2}

private noncomputable def field (β : Band) (j : Spacing) :=
  latticeField (N := 2) (varianceUnit _ (input β).positive.twoPoint_nonneg)
    j

private theorem pair (hl : HasFieldLimit atTop (fun j => sample (b j) (u j)) P)
    (f g : RealTest) :
    Tendsto (fun j => ∫ σ, field (b j) (u j) σ (componentTest 0 f) *
      field (b j) (u j) σ (componentTest 0 g) ∂(XY.freeState (b j)).toMeasure)
      atTop (𝓝 (windowPair P 0 f g)) := by
  have h := (hl.2 2 ![componentTest 0 f,componentTest 0 g]).2.2
  simp only [sample, weight, (isLatticeField _).mixedMoment_map] at h
  simpa only [field,mixedMoment,windowPair,Fin.prod_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one] using h

private theorem indexed (hl : HasFieldLimit atTop (fun j => sample (b j) (u j)) P)
    {I : Type} [Fintype I] (l : I → Fin (2 : ℕ+)) (f : I → RealTest) :
    Tendsto (fun k => ∫ σ, ∏ j, field (b k) (u k) σ (componentTest (l j) (f j))
      ∂(XY.freeState (b k)).toMeasure)
      atTop (𝓝 (∫ ω, ∏ j, ω (componentTest (l j) (f j)) ∂P.toMeasure)) := by
  let e := (Fintype.equivFin I).symm
  have h := (hl.2 (Fintype.card I) (fun j => componentTest (l (e j)) (f (e j)))).2.2
  simp only [sample, weight, (isLatticeField _).mixedMoment_map] at h
  simpa only [field,mixedMoment,← Equiv.prod_comp e] using h

theorem charge (hl : HasFieldLimit atTop (fun j => sample (b j) (u j)) P) :
    JointChargeMoments P 0 := by
  intro J inst dec l f g d _ hf hd
  let K (m : ℕ) (j k : J) :=
    ∫ σ, field (b m) (u m) σ (componentTest 0 (g j)) *
      field (b m) (u m) σ (componentTest 0 (g k)) ∂(XY.freeState (b m)).toMeasure
  exact le_of_tendsto_of_tendsto (indexed hl l f).abs
    (tendsto_offDiagonal d (K := K) (fun j k => pair hl (g j) (g k)))
    (Eventually.of_forall fun m => (source (b m)).grid
      (isLatticeField (varianceUnit _ (input (b m)).positive.twoPoint_nonneg))
        (u m) l f g d hf hd)

theorem windowEstimate (hu : Vanishing u)
    (hl : HasFieldLimit atTop (fun j => sample (b j) (u j)) P) :
    WindowEstimate P 0 gridDecayConstant := by
  intro f g hf hp hfm hgm r hr hsep
  have ha := hu
  have hm := ((tendsto_gridMass ha f).mul (tendsto_gridMass ha g)).const_mul
    (gridDecayConstant * (r⁻¹ ^ 3 + r⁻¹))
  rw [hfm,hgm,mul_one,mul_one] at hm
  refine le_of_tendsto_of_tendsto (pair hl f g) hm (Eventually.of_forall fun j => ?_)
  have hi := input (b j)
  exact grid_pair_le hi.reflected hi.symmetric
    (isLatticeField (varianceUnit _ hi.positive.twoPoint_nonneg)) (u j) 0 hf hp hr hsep

theorem realize (hu : Vanishing u)
    (hl : HasFieldLimit atTop (fun j => sample (b j) (u j)) P)
    (hm : RepresentsMoments P M)
    (hj : Joint (fun j => XY.freeState (b j)) u M) :
    ∃ W : JointDistribution 2 (Fin 2), Reconstructs P M W := by
  obtain ⟨_,h₀⟩ := hj.exists_separatedDensity
  have hr := hj.mirrors
  have hc := charge hl
  have hw := windowEstimate hu hl
  obtain ⟨_,hd⟩ := h₀.exists_chart hm hr (hc.separated hw)
  have hstep := hd.sorted hm hr (hc.chain hw gridDecayConstant_pos.le)
  have hos := hj.os hm (hj.separated hd hstep)
  let V := Critical.Rotation.points (hr.axis 0) hd hm
  obtain ⟨A⟩ := V.exists_insertion hd hm (hc.chain hw gridDecayConstant_pos.le)
  obtain ⟨T,_⟩ := A.time_estimate hd hm (hc.gap hw gridDecayConstant_pos.le)
  have h1 : ∀ l, M 1 l = 0 := fun l => ContinuousLinearMap.ext fun f =>
    hj.odd odd_one l f
  have hwick := Critical.Reconstruction.Chain.wick T hd hos h1
  exact ⟨_, hm, hos, hwick, Critical.Reconstruction.Chain.multiplet T hd hos h1,
    fun i => Critical.Reconstruction.zero_of_euclidean_zero hwick
      (fun f => hj.odd odd_one (fun _ => i) f.val)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction

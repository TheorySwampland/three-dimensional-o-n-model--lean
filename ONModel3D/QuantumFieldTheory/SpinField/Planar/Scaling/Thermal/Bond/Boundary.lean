module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Window
import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Limit

/-! Restriction to the actual finite exterior boundary. In particular a
magnetic window in the inner annulus and a true centered bond give
predictions in the same space of boundary functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

abbrev Observable := C(SpinConfiguration 2,ℝ)

def Boundary (a : ℝ) (n : ℕ) (G : Observable) : Prop :=
  DependsOn G (↑(neighborhood (ball (width a n)) \ ball (width a n)) : Set Site)

def response (ν : State) {S : LatticeFamily} (hS : IsRawField S) (f : RealTest)
    (n : ℕ) (hn : 0 < n) (a : ℝ) (W : Test) : Observable :=
  ⟨_, continuous_resample betaChi (ball (width a n)) (sample ν hS f (reciprocal n hn) W)⟩

variable {ν : State} {S : LatticeFamily} {hS : IsRawField S} {f : RealTest}
    {n : ℕ} {a b : ℝ} {W : Test} {G H : Observable}

theorem sample_inner (hn : 0 < n) (hb : 0 < b) (ha : 4*b < a) (hW : Annular b W) :
    DependsOn (sample ν hS f (reciprocal n hn) W) (ball (width a n) : Set Site) := by
  intro σ τ h
  apply hW
  intro g hg
  have hs := ((lattice_scaled hS (probeUnit ν S f)) (reciprocal n hn)).2
  refine ((hs σ g).congr_fun ?_).unique (hs τ g)
  intro x
  by_cases hx : x ∈ ball (width a n)
  · rw [h x hx]
  · have he : ‖NonGaussian.Height.point x‖ / (n : ℝ) ∉ Set.Ioo (b/4) (b/2) := by
      intro hi
      apply hx
      apply mem_ball.mpr
      unfold width
      have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      nlinarith only [(div_lt_iff₀ hn').mp hi.2, mul_lt_mul_of_pos_right ha hn',
        mul_pos hb hn']
    rw [hg _ (by rwa [radius_sample]), inner_zero_left, inner_zero_left]

theorem boundary_response (hn : 0 < n) (hb : 0 < b) (ha : 4*b < a) (hW : Annular b W) :
    Boundary a n (response ν hS f n hn a W) := by
  obtain ⟨F,hF⟩ := Stiffness.Decouple.exists_observe
    (sample_inner (ν := ν) (hS := hS) (f := f) hn hb ha hW)
  have hh := Stiffness.Window.dependsOn_resample betaChi (Finset.Subset.refl _) F
  rw [hF] at hh
  exact hh

theorem boundary_bond (ν : State) (h : 1 < width a n) :
    Boundary a n (wall ν (width a n) 0) := by
  have hh := wall_depends ν h 0
  rw [move_zero] at hh
  exact hh

theorem Boundary.sub_smul (hg : Boundary a n G) (hh : Boundary a n H) (c : ℝ) :
    Boundary a n (G - c • H) := by
  intro σ τ he
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, hg he, hh he]

theorem Boundary.fill (hg : Boundary a n G) (σ : SpinConfiguration 2)
    (η : Pattern 2 (ball (width a n))) : G (fillRegion (ball (width a n)) σ η) = G σ := by
  refine hg fun x hx => ?_
  exact dite_eq_right (Finset.mem_sdiff.mp hx).2

theorem Boundary.window (hg : Boundary a n G) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (f : RealTest) (hn : 0 < n) (W : Test) :
    ⟪window ν hS f n hn a W, ContinuousMap.toLp 2 ν.toMeasure ℝ G⟫_ℝ =
      ∫ σ, sample ν hS f (reciprocal n hn) W σ * G σ ∂ν.toMeasure := by
  rw [real_inner_comm, Bond.window, ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply, star_trivial, ContinuousMap.coe_mk]
  exact (exterior_pair hν _ _ _ hg.fill).symm

theorem Boundary.heat (hg : Boundary a n G) (hν : IsFreeBoundaryState betaChi ν) :
    ⟪P ν (width a n) 0, ContinuousMap.toLp 2 ν.toMeasure ℝ G⟫_ℝ =
      ∫ σ, Unit.U ν 0 σ * G σ ∂ν.toMeasure := by
  rw [real_inner_comm, P, ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply, star_trivial, wall_origin]
  exact (exterior_pair hν _ _ _ hg.fill).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end

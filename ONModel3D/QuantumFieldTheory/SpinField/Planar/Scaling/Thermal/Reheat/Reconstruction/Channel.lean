module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! The thermal channel uses the canonical kernel in component units.
For the inversion part it suffices to test differences of words in one
open patch, in each case on the original row and with the original
field multiplier. The separate radial hypotheses concern this fixed
four-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open FirstZero.Ball (RealWord Analytic Similar Acts)
open Length (Band)
open QFTInfra.WightmanAxiom
open StatisticalMechanics.PhaseDiagram
open scoped Topology

/-- The full-spin normalization becomes the component normalization
by one factor of `√2` for each insertion. -/
def componentKernel (P : FieldLaw 2) : Kernel 2 :=
  Equator.Magnetic.kernel (P.map (fun ω => Real.sqrt 2 • ω))

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {Δ e : ℝ} {V : Set (Point 2)} {T : RealTest →ₗ[ℝ] RealTest}

theorem Realization.canonical (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) :
    ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)),
      Reconstructs (P.map (fun ω => Real.sqrt 2 • ω)) M W ∧
      RepresentsSeparated M (componentKernel P) ∧ Analytic (componentKernel P) ∧
      Similar (componentKernel P) Δ ∧ UnitTwoPoint (componentKernel P) Δ := by
  obtain ⟨M,W,K,hr,hk,ha,hd,hu⟩ := family_kernel hS (S := S) (P := P) ⟨b,a,z,h⟩ hs
  have hm := Equator.Magnetic.represents hr.1 hk
  have hc := Equator.Magnetic.analytic hr.1 hk ha
  refine ⟨M,W,hr,hm,hc,?_,?_⟩
  · intro n l x hx Q d r hQ hR
    have hi : Function.Injective (fun i => r • Q.mulVec (x i) + d) := by
      intro i j he
      have hl := smul_right_injective (Point 2) hR.ne' (add_right_cancel he)
      exact hx ((ConstructiveQFT.Model.Ising3D.ScalingLimit.rotationPointEquiv Q hQ).injective hl)
    rw [componentKernel, Equator.Magnetic.kernel_eq hr.1 hk l hi,
      Equator.Magnetic.kernel_eq hr.1 hk l hx]
    exact hd n l x hx Q d r hQ hR
  · intro i j x y hxy
    have hi : Function.Injective (![x,y] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hxy
    exact (Equator.Magnetic.kernel_eq hr.1 hk ![i,j] hi).trans (hu i j x y hxy)

theorem Realization.conformal_of_mesh (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) (ht : Acts Δ T) (ho : IsOpen V) (hn : V.Nonempty) (hz : 0 ∉ V)
    (he : ∀ {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → RealTest),
      (∀ i, HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ V) →
      Tendsto (fun j =>
        RealWord (law (XY.freeState (b j)) S (fun _ => z j) (a j)) l f -
        RealWord (law (XY.freeState (b j)) S (fun _ => z j) (a j)) l (T ∘ f))
        atTop (𝓝 0)) :
    Conformal (componentKernel P) Δ := by
  obtain ⟨M,W,hr,hk,ha,hd,_⟩ := h.canonical hS hs
  refine FirstZero.Ball.transport hr.1 hk ha ht ho hn hz ?_ hd
  intro n l f hf
  have hu (g : Fin n → RealTest) :
      Tendsto (fun j => RealWord (law (XY.freeState (b j)) S (fun _ => z j) (a j)) l g)
        atTop (𝓝 (RealWord P l g)) := (h.field.2 n (fun i => componentTest (l i) (g i))).2.2
  have hlim := sub_eq_zero.mp (tendsto_nhds_unique ((hu f).sub (hu (T ∘ f))) (he l f hf))
  simp only [RealWord,mixedMoment_map_smul]
  exact congrArg (_ * ·) hlim

theorem Realization.channel (h : Realization S b a z P) (hS : IsRawField S)
    (hc : Conformal (componentKernel P) Δ)
    {μ : Crossing.Spectrum} (hr : Crossing.Resolution (componentKernel P 4) Δ μ)
    (hb : Crossing.Spectrum.SpinBound μ) (he : ∀ᵐ x ∂μ .singlet, e ≤ x.1) :
    Infrared.Channel P Δ e := by
  obtain ⟨M,W,hW⟩ := h.reconstructs hS
  have hR := reconstructs_smul hW ⟨Real.sqrt 2, Real.sqrt_pos.mpr zero_lt_two⟩
  obtain ⟨K,hk,_⟩ := FirstZero.Ball.exists_analytic hR
  exact ⟨_,_,μ,hR.1,Equator.Magnetic.represents hR.1 hk,hc,hr,hb,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end

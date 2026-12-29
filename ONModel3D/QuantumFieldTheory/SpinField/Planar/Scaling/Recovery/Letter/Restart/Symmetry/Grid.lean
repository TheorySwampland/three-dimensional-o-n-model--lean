module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Grid.Gaussian

/-! The half-step displacement converts signed coordinate changes
to exact permutations of the reported letters. Independent heights
can simultaneously be pulled back through any finite reindexing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry.Grid

open MeasureTheory UniqueCFT.Geometry.Sector.Level.Mesh

open Quantize.Plan

variable {I J H : Type} [Fintype I] [Fintype J] [MeasurableSpace H] {m : ℕ}

theorem chance_pull (hm : 0 < m) (g : Signed I) (b : I → Index m) (x : I → ℝ) :
    chance (g.pull (reverse m) b) (fun i => g.vector x i + (2*(m:ℝ))⁻¹) =
      chance b (fun i => x i + (2*(m:ℝ))⁻¹) := by
  refine Eq.trans ?_ (Equiv.prod_comp g.perm fun i => scalar (b i) (x i + (2*(m:ℝ))⁻¹))
  refine Finset.prod_congr rfl ?_
  intro i _
  simp only [Signed.vector,Signed.pull,Signed.twist]
  split
  · exact scalar_reverse hm _ _
  rfl

theorem mass (P : Quantize.Plan H (volume : Measure unitInterval))
    (ρ : Equiv.Perm J) (g : Signed I) {F G : (J → unitInterval) → I → ℝ}
    (hF : Measurable F) (hG : Measurable G) (he : ∀ e, G (e ∘ ρ) = g.vector (F e))
    (a : J → H) (b : I → Index P.m) :
    ((P.power J).partition I).mass (bias P.m G) (a ∘ ρ, g.pull (reverse P.m) b) =
      ((P.power J).partition I).mass (bias P.m F) (a,b) := by
  let U := MeasurableEquiv.piCongrLeft (fun _ : J => unitInterval) ρ.symm
  let μ := Measure.pi fun _ : J => (volume : Measure unitInterval)
  have hu : MeasurePreserving U μ μ :=
    measurePreserving_piCongrLeft (fun _ : J => (volume : Measure unitInterval)) ρ.symm
  have hx (e : J → unitInterval) : U e = e ∘ ρ := by
    funext j
    obtain ⟨i,rfl⟩ := ρ.symm.surjective j
    simp only [U,MeasurableEquiv.piCongrLeft_apply_apply,Function.comp_apply,Equiv.apply_symm_apply]
  have hh : U ⁻¹' ((P.power J).height ⁻¹' {a ∘ ρ}) = (P.power J).height ⁻¹' {a} := by
    ext e
    simp only [Set.mem_preimage,Set.mem_singleton_iff,hx,power]
    exact ⟨fun h => funext fun j => by simpa using congrFun h (ρ.symm j),
      fun h => by rw [← Function.comp_assoc,h]⟩
  refine ((P.power J).mass_eq (measurable_bias P.m hG) (a ∘ ρ) (g.pull (reverse P.m) b)).trans ?_
  refine Eq.trans ?_ ((P.power J).mass_eq (measurable_bias P.m hF) a b).symm
  have hs := hu.restrict_preimage_emb U.measurableEmbedding
    ((P.power J).height ⁻¹' {a ∘ ρ})
  rw [hh] at hs
  refine ((hs.integral_comp U.measurableEmbedding
    (fun e => chance (g.pull (reverse P.m) b) (bias P.m G e))).symm).trans ?_
  refine integral_congr_ae (.of_forall fun e => ?_)
  change chance (g.pull (reverse P.m) b) (bias P.m G (U e)) = chance b (bias P.m F e)
  rw [hx]
  unfold bias
  rw [he]
  exact chance_pull P.size g b (F e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry.Grid
end

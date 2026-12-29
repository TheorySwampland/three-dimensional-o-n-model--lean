module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Chart
public import UniqueCFT.Conformal.Modular.Sector.Four

/-! The real local spaces of a physical vacuum form the network used
by the axis experiment. Open coverings give approximation without a
monotonicity requirement on the approximating regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Sector Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E}

def network (G : Ground E) : Network E := fun U => localSpace (G.net.alg U) G.vacuum

theorem mono (G : Ground E) : Monotone (network G) :=
  fun _ _ h => localSpace_mono (G.net.mono h) _

theorem inside (G : Ground E) {U : Region} {V : ℕ → Region}
    (hu : IsOpen U) (hv : Covers U V) :
    Approximates (fun n => network G (V n)) (network G U) := by
  have hi : LocalLower G.net U (fun n => G.net.alg (V n)) atTop := by
    intro p hp
    obtain ⟨T, ht, hpt, h⟩ := hv p hp
    exact ⟨T, ht, hpt, h.mono fun _ hh => G.net.mono hh⟩
  intro x hx
  exact ⟨fun n => proj (network G (V n)) x, fun _ => proj_mem _ _,
    mem_innerLimit.mp (eventual_inner (hi.core hu) G.vacuum hx)⟩

theorem standard_space (h : StandardAt M Ω) : Standard (localSpace M Ω) :=
  ⟨standard h.1 h.2, rfl⟩

theorem boosted (h : StandardAt M Ω) (t : ℝ) (x : E) :
    evolution (localSpace M Ω) t x = boostAt Ω M (Real.exp t) x := by
  rw [boostAt_eq h, Real.log_exp]
  exact DFunLike.congr_fun (evolution_standard (standard h.1 h.2) t) x

theorem boosted_inv (h : StandardAt M Ω) (t : ℝ) (x : E) :
    evolution (localSpace M Ω) (-t) x = (boostAt Ω M (Real.exp t))⁻¹ x := by
  rw [boosted h, boostAt_eq h, boostAt_eq h, Real.log_exp, Real.log_exp, unitary_neg]

theorem corners {G : Ground E} (K : Kinematics G) (h : Sector.DiskLaw G) :
    CompactCorners (network G) := by
  intro c t z A B C D hc ht h₄ _ _ _ _
  apply ratio_of_motion
  intro s x
  have ha := Sector.standard_sector G hc ht h₄.fit11
  have hb := Sector.standard_sector G hc ht h₄.fit01
  have hp := Sector.standard_sector G hc ht h₄.fit10
  have hd := Sector.standard_sector G hc ht h₄.fit00
  unfold network
  rw [boosted ha, boosted_inv hb, boosted hp, boosted_inv hd]
  exact congrArg (fun V : Motion E => V x) (Sector.four K h hc ht h₄ (Real.exp_pos s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum
end

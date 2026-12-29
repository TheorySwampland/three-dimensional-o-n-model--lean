module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Local
public import UniqueCFT.Conformal.Sector.Propagation

/-! The two geometric equalities on one vacuum supply the physical
chart. Continuity of the angular translations follows from the
covariance of the ordinary wedge boost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Sector Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E}

theorem shift_limit (K : Kinematics G) (x : E) :
    Tendsto (fun t => K.weyl.op 0 t x) (𝓝 0) (𝓝 x) := by
  have hr : Tendsto (fun t : ℝ => t + 1) (𝓝 0) (𝓝 1) := by
    simpa only [zero_add] using (show Continuous (fun t : ℝ => t + 1) by fun_prop).tendsto 0
  obtain ⟨hu,hv⟩ := G.base.realized.continuous hr
  have hc (A : Motion E) : StrongLimit (fun _ : ℝ => A) (𝓝 0) A := fun _ => tendsto_const_nhds
  have hp := (((hu.mul (hc (K.weyl.op 0 1))).mul hv).mul (hc ((K.weyl.op 0 1)⁻¹))) x
  rw [one_mul, mul_one, mul_inv_cancel] at hp
  refine hp.congr' ?_
  filter_upwards [hr.eventually (lt_mem_nhds one_pos)] with t ht
  change (boostAt G.vacuum (G.net.cut 0) (t+1) * K.weyl.op 0 1 *
    (boostAt G.vacuum (G.net.cut 0) (t+1))⁻¹ * (K.weyl.op 0 1)⁻¹) x = _
  rw [K.boost_weyl _ ht, mul_assoc (K.weyl.op _ _), mul_inv_cancel, mul_one, K.weyl.inv,
    K.weyl.product]
  simp

theorem covariant {U V : Region} {T : Motion E}
    (ht : T G.vacuum = G.vacuum) (he : conjugate T (G.net.alg U) = G.net.alg V) (x : E) :
    x ∈ network G U ↔ T x ∈ network G V := by
  simpa only [network, ht, he] using localSpace_covariant T (G.net.alg U) G.vacuum x

theorem chart (K : Kinematics G) (hD : Sector.DiskLaw G)
    (hP : UniqueCFT.Entropy.Pulse.Propagates G.net)
    (hR : UniqueCFT.Entropy.Sector.Rays G)
    {W : Motion E} (hW : W G.vacuum = G.vacuum)
    (hw : ∀ V : Region, IsOpen V → conjugate W (G.net.alg V) = G.net.alg (halfTurn '' V)) :
    Chart (network G) where
  mono := mono G
  inside hu _ hv := inside G hu hv
  standard hc ht hf := standard_space (Sector.standard_sector G hc ht hf)
  removes hb hf := by
    obtain ⟨_,_,d,_,hl⟩ := hf
    unfold network
    rw [UniqueCFT.Entropy.Sector.sector_eq_cone hP hR hb ⟨d,fun y => (hl y).2⟩]
  frame m := by
    refine ⟨W * K.weyl.op 0 (-m), ?_⟩
    intro F H hm x
    refine covariant ?_ ?_ x
    · change W (K.weyl.op 0 (-m) G.vacuum) = _
      rw [K.vacuum_weyl, hW]
    · rw [conjugate_mul, K.weyl_image _ _ _ (isOpen_cone _),
        hw _ (UniqueCFT.Entropy.Pulse.open_weylMove _ _ (isOpen_cone _)), image_image]
      exact congrArg G.net.alg hm.image
  translate := ⟨K.weyl.op 0, shift_limit K, fun t F =>
    covariant (K.vacuum_weyl _ _) (Sector.cone_shift K t F)⟩
  corners := corners K hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum

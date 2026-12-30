module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Clock

/-! On two grids of the same magnetic law, the vacuum isomorphism
transports the cone dilation, the disk conjugation and the full
radial contraction. No identification of the charge labels is needed. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Equator.Peak.Wall.Width.Intrinsic
open Equator.Rigid.Special.Axis.Dilation (Space Speed core forward unit along_apply)
open Thermal.Dose.Transport.Physical (inversion scaling disk_standard radial radial_apply unitRadial unit_mem)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (Motion Translation Point ofSpaceTime)
open UniqueCFT.Entropy.Planar (represent)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Entropy.Pressure (heat)
open UniqueCFT.Diamond.Domain (vertical)

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {G : Ground H} {G' : Ground K} {T : Translation H} {T' : Translation K}
    {R : ℝ → Motion H} {R' : ℝ → Motion K} {U : H ≃ₗᵢ[ℂ] K}

open Equator.Rigid.Special.Axis.MagneticNet (compress modular_transport)
open UniqueCFT.Entropy.Planar (mem_represent represent_commutant)

variable (h : Speed G T) (h' : Speed G' T') (hu : U G.vacuum = G'.vacuum)
    (he : ∀ O : Set Point, represent U (G.net.alg O) = G'.net.alg O)

include h h' hu he

theorem scale (t : ℝ) (x : H) :
    U (scaling h t x) = scaling h' t (U x) := by
  have hm := represent_boost h.future h'.future hu (he forward) (Real.exp t) x
  rw [boostAt_eq h.future,boostAt_eq h'.future,Real.log_exp] at hm
  exact hm

theorem reflect (x : H) : U ((inversion h).act x) = (inversion h').act (U x) := by
  have hc (L : K →L[ℂ] K) : compress U.toLinearIsometry L = U.conjStarAlgEquiv.symm L := by
    rw [compress, show U.toLinearIsometry.toContinuousLinearMap = (U : H →L[ℂ] K) from rfl,
      U.adjoint_eq_symm]
    rfl
  have hd : represent U (Thermal.Dose.Transport.Physical.disk G 1) =
      Thermal.Dose.Transport.Physical.disk G' 1 := he (core 1)
  exact ((modular_transport (J := U.toLinearIsometry) (disk_standard h one_pos)
    (disk_standard h' one_pos) hu
    (fun L hL => by rw [hc, ← mem_represent, ← represent_commutant, hd]; exact hL)
    (fun L hL => by rw [hc, ← mem_represent, hd]; exact hL)).2 x).symm

theorem step (s : Space G T R) (s' : Space G' T' R') (x : H) :
    U (unitRadial (inversion h) (scaling h) (heat s.clock) x) =
      unitRadial (inversion h') (scaling h') (heat s'.clock) (U x) := by
  have ht : 0 ≤ (1 - Real.exp (-1)) / (1 + Real.exp (-1)) :=
    div_nonneg (sub_nonneg.mpr unit_mem.2.le) (add_nonneg zero_le_one unit_mem.1.le)
  unfold unitRadial
  rw [radial_apply,radial_apply]
  simp only [UniqueCFT.Entropy.PulseWord.Algebra.Conjugation.push_apply,
    reflect h h' hu he,scale h h' hu he,clock s s' hu he ht]

omit h h' hu he in
theorem transferred {μ : FieldLaw 2} (hg : Grid μ G) (hg' : Grid μ G')
    (s : Space G T R) (s' : Space G' T' R') (q : Speed G T) (q' : Speed G' T') :
    ∃ V : H ≃ₗᵢ[ℂ] K, ∀ x, V (unitRadial (inversion q) (scaling q) (heat s.clock) x) =
      unitRadial (inversion q') (scaling q') (heat s'.clock) (V x) := by
  obtain ⟨V,hΩ,ha⟩ := hg.equivalent hg'
  exact ⟨V,step q q' hΩ ha s s'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
end

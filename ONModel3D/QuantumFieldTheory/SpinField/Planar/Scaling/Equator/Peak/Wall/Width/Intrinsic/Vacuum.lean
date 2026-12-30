module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Sector

/-! Vacuum transport follows from the magnetic record and positivity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic

open Critical MeasureTheory
open Thermal.Dose.Transport.Physical
open Loop.Time.Lower.Frame (Sector Marks)
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Arm.Collar (Codes)
open Planar.Recovery.Plane.Arm.Product (cut)
open scoped InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H}
    {N : Set ℂ → VonNeumannAlgebra K} {F : VonNeumannAlgebra K} {Q : Set K}
    {μ : FieldLaw 2} {j : space μ →ₗᵢ[ℂ] H} {i : space μ →ₗᵢ[ℂ] K} {Ω : H} {Ψ : K}
    {X Y : Set ℂ} {B : Board M D P X Y} {B' : Board N F Q X Y} {C : Codes μ X Y}

private theorem marked_inner (s : Sector Ω M D j) (r : Sector Ψ N F i)
    {E : Set (Field 2)} {x : H} {y : K} (hx : Marks j E x) (hy : Marks i E y) :
    ⟪x, Ω⟫_ℂ = ⟪y, Ψ⟫_ℂ := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  have he : u = v := Subtype.ext (Lp.ext (hu.trans hv.symm))
  rw [← s.vacuum, ← r.vacuum, j.inner_map_map, i.inner_map_map, he]

/-- With fixed records, the vacuum is the unique positive root of the joint law. -/
theorem join_vacuum (s : Sector Ω M D j) (r : Sector Ψ N F i)
    (hΩ : Ω ∈ P) (hΨ : Ψ ∈ Q) (hB : B.Recorded Ω j C) (hB' : B'.Recorded Ψ i C)
    (h : B.T.law = B'.T.law) : join B B' h Ω = Ψ := by
  apply B'.E.symm.injective
  refine positive_eq_of_cuts ((B'.cone _).mp ?_) ((B'.cone _).mp ?_) ?_
  · rw [B'.E.apply_symm_apply]
    exact (join_cone B B' h Ω).mpr hΩ
  · rwa [B'.E.apply_symm_apply]
  intro t ht
  rw [← B'.E.inner_map_map, ← B'.E.inner_map_map (cut _ _ _ (B'.E.symm Ψ)), B'.E.apply_symm_apply,
    B'.E.apply_symm_apply]
  change ⟪B'.E.conjStarAlgEquiv (cut B'.T.law t ht) (join B B' h Ω), join B B' h Ω⟫_ℂ =
    ⟪B'.E.conjStarAlgEquiv (cut B'.T.law t ht) Ψ, Ψ⟫_ℂ
  rw [← join_cut, LinearIsometryEquiv.inner_map_map]
  exact marked_inner s r (hB.marks t ht) (hB'.marks t ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic

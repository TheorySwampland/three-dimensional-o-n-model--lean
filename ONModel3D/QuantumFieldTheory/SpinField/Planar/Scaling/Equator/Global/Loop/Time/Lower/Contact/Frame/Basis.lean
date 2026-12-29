module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Basis.Cover
public import UniqueCFT.Conformal.Spectrum.Horizontal

/-! Commutation on rational tiles extends to arbitrary disjoint open subsets of the frame. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open Set
open Contact (openSquare_open)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Entropy.PulseWord.Algebra (Apart)
open UniqueCFT.GNS.Spectrum.Completion (Generated)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H}

theorem basis_generate (G : Generated M) (u : Motion H) (W : Set ℂ)
    (h : ∀ i j : ℕ, closure (basis i).large ⊆ W → closure (basis j).large ⊆ W →
      Disjoint (closure (basis i).large) (closure (basis j).large) →
      conjugate u (M (basis i).small) ≤ (M (basis j).small).commutant)
    {X Y : Set ℂ} (hX : IsOpen X) (hY : IsOpen Y) (hXW : X ⊆ W) (hYW : Y ⊆ W)
    (hXY : Disjoint X Y) : conjugate u (M X) ≤ (M Y).commutant := by
  apply conjugate_le.mpr
  apply G.generate X _ hX
  intro x hx
  obtain ⟨i,hi,hiX⟩ := basis_cover X hX hx
  refine ⟨(basis i).small,openSquare_open _ _,hi,conjugate_le.mp ?_⟩
  have hy : Apart (M Y) (conjugate u (M (basis i).small)) := by
    apply G.generate Y _ hY
    intro y hy
    obtain ⟨j,hj,hjY⟩ := basis_cover Y hY hy
    have hij : Apart (conjugate u (M (basis i).small)) (M (basis j).small) :=
      h i j (hiX.trans hXW) (hjY.trans hYW) (hXY.mono hiX hjY)
    exact ⟨(basis j).small,openSquare_open _ _,hj,hij.symm⟩
  exact hy.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end

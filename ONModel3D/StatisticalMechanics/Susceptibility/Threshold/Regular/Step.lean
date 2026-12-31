module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Frame
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Riemann

/-! Local lattice estimates for the separated kernels. Only the ordinary
and remote two-point kernels need a second difference. The two derivatives
may use different coordinates of the first magnetic position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular

open Filter Direction Determinant PhaseDiagram.Decay.Tensor

abbrev PairTable := Site → Site → ℝ
abbrev TripleTable := Site → Site → Site → ℝ

def delta (d : Fin 3) (g : Site → ℝ) (x : Site) : ℝ :=
  g (x + Pi.single d 1) - g x

structure PairBound (r : ℕ) (C : ℝ) (P : PairTable) (x z : Site) : Prop where
  value : |P x z| ≤ C
  first : ∀ d, |delta d (fun u => P u z) x| ≤ C / r
  second : ∀ d, |delta d (P x) z| ≤ C / r
  mixed : ∀ d e, |delta d (delta e (fun u => P u z)) x| ≤ C / (r:ℝ)^2

structure TripleBound (r : ℕ) (C : ℝ) (Q : TripleTable) (y x z : Site) : Prop where
  value : |Q y x z| ≤ C
  insertion : ∀ d, |delta d (fun u => Q u x z) y| ≤ C / r
  first : ∀ d, |delta d (fun u => Q y u z) x| ≤ C / r
  second : ∀ d, |delta d (Q y x) z| ≤ C / r

def Represents (β : ℝ) (F : ℕ → Frame) (R : ℕ → ℕ)
    (M L : ℕ → PairTable) (G H : ℕ → TripleTable) : Prop :=
  ∀ᶠ i in atTop,
    (∀ x z, (F i).m β x z = M i (corner (R i) x) (corner (R i) z)) ∧
    (∀ x z, (F i).l β x z = L i (corner (R i) x) (corner (R i) z)) ∧
    (∀ y x z, (F i).f β y x z = G i (corner (R i) y) (corner (R i) x) (corner (R i) z)) ∧
    (∀ y x z, (F i).h β y x z = H i (corner (R i) y) (corner (R i) x) (corner (R i) z))

def Bound (R : ℕ → ℕ) (M L : ℕ → PairTable) (G H : ℕ → TripleTable) : Prop :=
  ∀ B J : ℕ, 1 ≤ B → 1 ≤ J → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
    ∀ x ∈ box (B*R i), ∀ z ∈ box (B*R i), ((8*(R i/J) : ℕ) : ℝ) < ‖x-z‖ →
      PairBound (R i) C (M i) x z ∧ PairBound (R i) C (L i) x z ∧
      ∀ y ∈ box (B*R i), ((8*(R i/J) : ℕ) : ℝ) < ‖y-x‖ →
        ((8*(R i/J) : ℕ) : ℝ) < ‖y-z‖ →
          TripleBound (R i) C (G i) y x z ∧ TripleBound (R i) C (H i) y x z

def Step (β : ℝ) (F : ℕ → Frame) (R : ℕ → ℕ) : Prop :=
  ∃ (M L : ℕ → PairTable) (G H : ℕ → TripleTable),
    Represents β F R M L G H ∧ Bound R M L G H

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular
end

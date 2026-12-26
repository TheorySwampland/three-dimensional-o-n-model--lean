module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Price
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Tower
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Form.Definition

/-! Rewrite mixtures of the physical readings using the observed
radial weight. The full projected record passes through the Gaussian
likelihood by the tower property. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.ChargeData

open Finset MeasureTheory Moderate
open Moderate.Coupling (Distinct)
open scoped InnerProductSpace

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β s h t : ℝ} {p : Site →+ T} {a b c d : Fin N}

open Cost (signal diagTest pairTest mag kernel plane triple)
open Pivot (f J u lift)
open Wick (mass)

theorem mix_diag (β : ℝ) (p : Site →+ T) (hab : a ≠ b) (s h : ℝ) (c : Fin N)
    (S : Finset T) (x : S → ℝ) (i k : T) :
    Price.mix S (Record.law (pendantAction β p a b s h)) (signal c) (diagTest b i k) x =
      mass (J β p) (u a h)
        (fun y => f β p a b s h c S x y * y (.inr i) b * y (.inr k) b) 1 := by
  simp only [mul_assoc]
  exact (Pivot.mass_f β p hab s h c S x (fun y => y (.inr i) b * y (.inr k) b)).symm

theorem mix_pair (β : ℝ) (p : Site →+ T) (hab : a ≠ b) (s h : ℝ) (c d : Fin N)
    (S : Finset T) (x : S → ℝ) (i j k : T) :
    Price.mix S (Record.law (pendantAction β p a b s h)) (signal c) (pairTest b d i j k) x =
      mass (J β p) (u a h) (fun y => f β p a b s h c S x y *
        y (.inr i) b * y (.inr k) b * y (.inr i) d * y (.inr j) d) 1 := by
  refine Eq.trans (Pivot.mass_f β p hab s h c S x
    (fun y => y (.inr i) d * y (.inr i) b * y (.inr j) d * y (.inr k) b)).symm ?_
  exact congrArg (fun F => mass (J β p) (u a h) F 1) (funext fun _ => by ring)

theorem mix_mag (β : ℝ) (p : Site →+ T) (hd : Distinct a b c d) (s h : ℝ)
    (S : Finset T) (x : S → ℝ) (i : T) :
    Price.mix S (Record.law (pendantAction β p a b s h)) (signal c)
        (mag hd.ab (pendantAction β p a b s h) univ i) x =
      mass (J β p) (u a h) (fun y => f β p a b s h c S x y * y (.inr i) a) 1 := by
  unfold mag
  rw [Cost.mix_full hd.ab (Anisotropy.continuous_pendantAction β p a b s h)
    hd.ac.symm hd.bc.symm S (by fun_prop) x]
  exact (Pivot.mass_f β p hd.ab s h c S x (fun y => y (.inr i) a)).symm

theorem mix_kernel (β : ℝ) (p : Site →+ T) (hd : Distinct a b c d) (s h : ℝ)
    (S : Finset T) (x : S → ℝ) (i j : T) :
    Price.mix S (Record.law (pendantAction β p a b s h)) (signal c)
        (kernel hd.ab (pendantAction β p a b s h) univ i j) x =
      mass (J β p) (u a h)
        (fun y => f β p a b s h c S x y * y (.inr i) b * y (.inr j) b) 1 := by
  unfold kernel
  rw [Cost.mix_full hd.ab (Anisotropy.continuous_pendantAction β p a b s h)
    hd.ac.symm hd.bc.symm S (Cost.continuous_diagTest b i j) x]
  exact mix_diag β p hd.ab s h c S x i j

theorem mix_triple (β : ℝ) (p : Site →+ T) (hd : Distinct a b c d) (s h : ℝ)
    (S : Finset T) (x : S → ℝ) (i j : T) :
    Price.mix S (Record.law (pendantAction β p a b s h)) (signal c)
        (triple hd.ab (pendantAction β p a b s h) univ i j) x =
      mass (J β p) (u a h)
        (fun y => f β p a b s h c S x y * y (.inr i) a * y (.inr i) b * y (.inr j) b) 1 := by
  unfold triple
  rw [Cost.mix_full hd.ab (Anisotropy.continuous_pendantAction β p a b s h)
    hd.ac.symm hd.bc.symm S (by fun_prop) x]
  refine Eq.trans (Pivot.mass_f β p hd.ab s h c S x
    (fun y => y (.inr i) a * y (.inr i) b * y (.inr j) b)).symm ?_
  exact congrArg (fun F => mass (J β p) (u a h) F 1) (funext fun _ => by ring)

theorem mix_plane (β : ℝ) (p : Site →+ T) (hd : Distinct a b c d) (s h : ℝ)
    (S : Finset T) (x : S → ℝ) (i j : T) :
    Price.mix S (Record.law (pendantAction β p a b s h)) (signal c)
        (plane hd.ab (pendantAction β p a b s h) univ i j) x =
      mass (J β p) (u a h) (fun y => f β p a b s h c S x y *
        (y (.inr i) a * y (.inr j) a - y (.inr i) b * y (.inr j) b)) 1 := by
  unfold plane
  rw [Cost.mix_full hd.ab (Anisotropy.continuous_pendantAction β p a b s h)
    hd.ac.symm hd.bc.symm S (by fun_prop) x]
  exact (Pivot.mass_f β p hd.ab s h c S x (fun y =>
    y (.inr i) a * y (.inr j) a - y (.inr i) b * y (.inr j) b)).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.ChargeData
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.GridTrial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Layer

/-! Normalize every magnetic leg in both angular copies. At one
configuration both copies use the same word. At two configurations
they use its signed difference and sum with its counterpart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature

open Critical Collision Filter MeasureTheory Set NonGaussian
open StatisticalMechanics.PhaseDiagram.XY (Charge)
open QFTInfra.Foundation (Point)
open Diagonal (Positions)
open scoped Topology

variable {ν : State} {t : ℝ} {u : ℕ → ℕ} {m : ℕ}
    {K : Fin m → Set (Point 2)}

def normalized (b : ℕ → ℝ) (w : Fin m → Point 2 → ℝ) (n : ℕ)
    (i : Fin m) (x : Point 2) := b n ^ 2 * w i x

variable (d : Marking ν t u) (j : Fin 3) (T : ℕ → Grid K)
    (l : Fin m → Bool) (b : ℕ → ℝ) (w : Fin m → Point 2 → ℝ)

theorem product_normalized (n : ℕ) (x : Position m) :
    product (normalized b w n) x = (b n ^ m)^2 * product w x := by
  simp only [product,normalized,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← pow_mul]
  rw [mul_comm (2:ℕ)]

def charge (n : ℕ) (x : Position m) := Sign.charge l ((T n).index x)

def layer (n k : ℕ) (c : Charge Site) : Layer :=
  Layer.lattice (row ν t (u n)) (d.word n) (d.bondCharge j n) (center d j n)
    (Unit.p ν (u n))⁻¹ (b n ^ k) c

def singleLayer (n : ℕ) (x : Position m) : Layer := layer d j b n m (charge T l n x)

def differenceLayer (n : ℕ) (z : Positions (Fin m)) : Layer :=
  layer d j b n (2*m) (charge T l n (first z) / charge T l n (second z))

def sumLayer (n : ℕ) (z : Positions (Fin m)) : Layer :=
  layer d j b n (2*m) (charge T l n (first z) * charge T l n (second z))

theorem line_eq (n : ℕ) (x : Position m) :
    line d j T l (normalized b w) n x =
      product w x * Layer.placement (singleLayer d j T l b n x) (singleLayer d j T l b n x) := by
  simp only [line,Grid.signed,product_normalized,singleLayer,layer,charge,Layer.lattice_placement]
  ring

theorem replica_eq (n : ℕ) (z : Positions (Fin m)) :
    replica d j T l (normalized b w) n z =
      Layer.mixed (product w (first z) * product w (second z))
        (differenceLayer d j T l b n z) (sumLayer d j T l b n z) := by
  simp only [replica,Grid.pairedSigned,product_normalized,differenceLayer,sumLayer,
    layer,charge,Layer.mixed,Layer.lattice_placement,show 2*m = m*2 by omega,pow_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature

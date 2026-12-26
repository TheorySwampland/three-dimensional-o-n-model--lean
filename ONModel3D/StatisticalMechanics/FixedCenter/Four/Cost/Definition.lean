module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Jensen
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak.Definition

/-! Spin readings for the two sampled endpoints. All prices use the
same set of previously read pendants. The sampling excess will be
estimated after integration, so both pointwise errors are zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost

open Finset MeasureTheory LeeYang PhaseDiagram Moderate
open Chance (selected both force vacant)
open scoped Classical

variable {T : Type} [Fintype T] [DecidableEq T]
  {N : ℕ+} {a b : Fin N}

abbrev Space (N : ℕ+) (T : Type) := Vertex T → Spin N

def signal (c : Fin N) : Space N T → T → ℝ := Weak.axis Sum.inr c

def diagTest (b : Fin N) (i k : T) (σ : Space N T) :=
  (σ (.inr i)).val b * (σ (.inr k)).val b

def pairTest (b d : Fin N) (i j k : T) (σ : Space N T) :=
  (σ (.inr i)).val d * (σ (.inr i)).val b * (σ (.inr j)).val d * (σ (.inr k)).val b

variable (hab : a ≠ b) (H : Space N T → ℝ) (S : Finset (Vertex T))

def mag (i : T) (σ : Space N T) :=
  look hab H (fun η => (η (.inr i)).val a) S σ

def harmonic (i : T) (σ : Space N T) :=
  look hab H (fun η => (η (.inr i)).val a ^ 2 - (η (.inr i)).val b ^ 2) S σ

def plane (i j : T) (σ : Space N T) :=
  look hab H (fun η => (η (.inr i)).val a * (η (.inr j)).val a -
    (η (.inr i)).val b * (η (.inr j)).val b) S σ

def triple (i j : T) (σ : Space N T) :=
  look hab H (fun η => (η (.inr i)).val a * (η (.inr i)).val b * (η (.inr j)).val b) S σ

def kernel (i j : T) (σ : Space N T) := look hab H (diagTest b i j) S σ

def data (t L : ℝ) (ω : T → Bool) (σ : Space N T) : Upper.Data T where
  x i := mag hab H (chosen ω) i σ
  A i := harmonic hab H (chosen ω) i σ
  B i j := plane hab H (chosen ω) i j σ
  H i j := triple hab H (chosen ω) i j σ
  K := Spectral.transverse hab H (chosen ω) σ
  D i := Price.J t (harmonic hab H (chosen ω) i σ) (3*mag hab H (chosen ω) i σ + L*t*1)
  R i j := Price.J t (plane hab H (chosen ω) i j σ)
    (3*triple hab H (chosen ω) i j σ + L*t*kernel hab H (chosen ω) i j σ)
  ε _ := 0
  δ _ _ := 0

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end

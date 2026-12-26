module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Split

/-! Two copies with the second set of signs reversed. A mark contributes
a unit charge on each sheet in this convention. The leading terms retain
the vacuum and at most one marked crossing on each sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

open NonGaussian.Bridge Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

def twin (p n a b : I → ℕ) : ℝ :=
  ∑ i, ∑ j, (p i : ℝ) * b j * response g 1 i j *
    cross g 1 n (p - Pi.single i 1) (b - Pi.single j 1) a

namespace Pair

def joint (p n s t a b : I → ℕ) : ℝ :=
  residual g 1 (p+a) (n+b) * residual g 1 (s+a) (t+b)

def empty (p n s t a b : I → ℕ) : ℝ :=
  residual g 1 p n * residual g 1 s t * residual g 1 a b ^ 2

def pick (p n s t a b : I → ℕ) : ℝ :=
  ∑ i, (a i : ℝ) * residual g 1 (p + Pi.single i 1) n *
    residual g 1 (s + Pi.single i 1) t * residual g 1 (a - Pi.single i 1) b ^ 2

def leading (p n s t a b : I → ℕ) : ℝ :=
  empty g p n s t a b + pick g p n s t a b + pick g n p t s b a

/-- Two different marks are attached to the two sheets. -/
def different (p n s t a b : I → ℕ) : ℝ :=
  ∑ i, (a i : ℝ) * residual g 1 (p + Pi.single i 1) n * residual g 1 (a - Pi.single i 1) b *
    ∑ j, ((a - Pi.single i 1 : I → ℕ) j : ℝ) * residual g 1 (s + Pi.single j 1) t *
      residual g 1 (a - Pi.single j 1) b

/-- Two or more crossings on the first sheet. -/
def extra (p n s t a b : I → ℕ) : ℝ :=
  (twin g p n a b + twice g 1 n p b a) * residual g 1 (s+a) (t+b)

/-- A crossed pairing after flipping the whole neutral group. -/
def flip (p n s t a b : I → ℕ) : ℝ :=
  twin g p n b a * residual g 1 s t * residual g 1 a b

/-- One mark chosen on the second sheet, with a different crossing
on the first sheet after flipping the rest of the group. -/
def marked (p n s t a b : I → ℕ) : ℝ :=
  ∑ i, (a i : ℝ) * cross g 1 (p + Pi.single i 1) n b (a - Pi.single i 1) *
    residual g 1 (s + Pi.single i 1) t * residual g 1 (a - Pi.single i 1) b

def cost (p n s t a b : I → ℕ) : ℝ :=
  extra g p n s t a b + flip g p n s t a b + marked g p n s t a b +
    different g p n s t a b

def error (p n s t a b : I → ℕ) : ℝ :=
  cost g p n s t a b + cost g s t p n a b +
    (cost g n p t s b a + cost g t s n p b a)

end Pair
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
end

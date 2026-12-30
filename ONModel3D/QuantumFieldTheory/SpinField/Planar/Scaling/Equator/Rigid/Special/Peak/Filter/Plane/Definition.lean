module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Smear

/-! Jointly smooth operators on an annulus. The time evolution and its
conjugate use a common dilation with opposite weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set
open UniqueCFT.Geometry.Wedge (Motion Flow conjugate mem_conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Radial (Strong moved smooth near)
open Real (exp log)
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {V : Motion H} {l : Flow (Motion H)}
    {A B : H →L[ℂ] H} {x y : H} {s t r b : ℝ}

/-- Coordinates for a time shift, a dilation, and the opposite shift. -/
abbrev Parameter := ℝ × ℝ × ℝ

def opposite (U : ℝ → Motion H) (V : Motion H) (t : ℝ) : Motion H := V * U t * V

def transport (U : ℝ → Motion H) (V : Motion H) (l : Flow (Motion H)) (g : Parameter) :
    Motion H :=
  U g.1 * l g.2.1 * opposite U V g.2.2

def path (U : ℝ → Motion H) (V : Motion H) (l : Flow (Motion H)) (x : H)
    (g : Parameter) : H :=
  U g.1 (l g.2.1 (opposite U V g.2.2 x))

theorem path_eq (g : Parameter) : path U V l x g = transport U V l g x := rfl

/-- The real time form of the exchange law. -/
structure Relations (U : ℝ → Motion H) (V : Motion H) (l : Flow (Motion H)) : Prop where
  group : Radial.Group U
  strong : Strong U
  scaling : Strong l
  square : V * V = 1
  up : ∀ s t, l s * U t = U (exp s * t) * l s
  flip : ∀ s, V * l s = l (-s) * V
  exchange : ∀ {k u : ℝ}, 0 < 1-k*u → opposite U V k * U u =
    U (u/(1-k*u)) * l (-2*log (1-k*u)) * opposite U V (k/(1-k*u))

namespace Relations

variable (h : Relations U V l)
include h

theorem twice (x : H) : V (V x) = x := DFunLike.congr_fun h.square x

theorem inverted : V⁻¹ = V := (mul_eq_one_iff_eq_inv.mp h.square).symm

theorem other : Radial.Group (opposite U V) where
  zero := by rw [opposite,h.group.zero,mul_one,h.square]
  add s t := by
    rw [opposite,opposite,opposite,h.group.add]
    simp only [mul_assoc,show ∀ x, V * (V * x) = x from fun x => by
      rw [← mul_assoc,h.square,one_mul]]

theorem strong_other : Strong (opposite U V) := fun x => V.continuous.comp (h.strong (V x))

theorem flip_shift (s : ℝ) : V * U s = opposite U V s * V := by
  rw [opposite,mul_assoc,h.square,mul_one]

theorem shift_flip (s : ℝ) : V * opposite U V s = U s * V := by
  rw [opposite,← mul_assoc,← mul_assoc,h.square,one_mul]

theorem down (s t : ℝ) : l s * opposite U V t = opposite U V (exp (-s)*t) * l s := by
  have he := h.flip (-s)
  rw [neg_neg] at he
  rw [opposite,opposite,← mul_assoc,← mul_assoc,← he,mul_assoc V (l _),h.up,
    mul_assoc (V * U _) V (l s),h.flip]
  simp only [mul_assoc]

theorem identity : transport U V l 0 = 1 := by
  change U 0 * l 0 * opposite U V 0 = 1
  rw [h.group.zero,l.zero,h.other.zero,one_mul,one_mul]

end Relations

variable [CompleteSpace H] {G : Ground H}

/-- The operator orbit in the same three coordinates. -/
def sweep (U : ℝ → Motion H) (V : Motion H) (l : Flow (Motion H))
    (A : H →L[ℂ] H) (g : Parameter) : H →L[ℂ] H :=
  moved U (moved l (moved (opposite U V) A g.2.2) g.2.1) g.1

theorem sweep_eq (g : Parameter) :
    sweep U V l A g = (transport U V l g).conjStarAlgEquiv A := by
  ext
  rfl

/-- Spatial support is required on both sides of inversion. -/
structure Placed (G : Ground H) (V : Motion H) (r : ℝ) (A : H →L[ℂ] H) : Prop where
  direct : A ∈ G.net.alg (near r)
  inverse : V.conjStarAlgEquiv A ∈ G.net.alg (near r)

/-- A local operator with smooth norm orbit in all three parameters. -/
structure Joint (G : Ground H) (U : ℝ → Motion H) (V : Motion H) (l : Flow (Motion H))
    (r : ℝ) (A : H →L[ℂ] H) : Prop where
  direct : A ∈ smooth U (G.net.alg (near r))
  inverse : V.conjStarAlgEquiv A ∈ smooth U (G.net.alg (near r))
  chart : ContDiffAt ℝ ∞ (sweep U V l A) 0

/-- The geometric data used to localize smooth averages in the annulus. -/
structure Region (G : Ground H) (U : ℝ → Motion H) (V : Motion H) (l : Flow (Motion H)) : Prop
    extends Relations U V l where
  fixed : ∀ s, U s G.vacuum = G.vacuum
  fixed_scale : ∀ s, l s G.vacuum = G.vacuum
  fixed_flip : V G.vacuum = G.vacuum
  move : ∀ {r b t : ℝ}, r + |t| ≤ b →
    conjugate (U t) (G.net.alg (near r)) ≤ G.net.alg (near b)
  scale : ∀ s r, 0 < r → conjugate (l s) (G.net.alg (near r)) = G.net.alg (near (exp s*r))
  out : ∀ r, 0 < r → conjugate V (G.net.alg (near r)) = (G.net.alg (near r⁻¹)).commutant
  dense : Dense {x | ∃ A, Placed G V 2 A ∧ A G.vacuum = x}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end

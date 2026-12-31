module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Result
public import UniqueCFT.Entropy.WordTransport

/-! Two actions agreeing outside a bounded set are compared by their values on the separating vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Loop.Time hiding plane
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Thin (Advance)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : H} {V U : Motion H} {A B : Set ℂ}
    {τ : ℕ → ℝ} {ℱ : Filter Light.Index}

local notation "𝓜" => planeNet G.net

open Filter
open scoped Topology InnerProductSpace
open UniqueCFT.Entropy.Pulse (planeNet_open)
open UniqueCFT.Geometry.Pulse (bounded_develop isOpen_develop)
open UniqueCFT.Cap (rotate)

namespace Fold

variable {F L : Point → Point} {W Z : Motion H}

abbrev op (U : Motion H) := U.toContinuousLinearEquiv.toContinuousLinearMap

def Patch (G : Ground H) (U : Motion H) : Prop :=
  ∃ R : Set Point, IsOpen R ∧ Bornology.IsBounded R ∧ op U ∈ G.net.alg R

def Separates (G : Ground H) (X : H) : Prop :=
  ∀ R : Set Point, IsOpen R → Bornology.IsBounded R → Cyclic (G.net.alg R).commutant X

theorem Patch.mul (p : Patch G U) (q : Patch G V) : Patch G (U*V) := by
  obtain ⟨R,ho,hb,h⟩ := p
  obtain ⟨S,ho',hb',h'⟩ := q
  exact ⟨R ∪ S,ho.union ho',hb.union hb',(G.net.alg (R ∪ S)).mul_mem
    (G.net.mono subset_union_left h) (G.net.mono subset_union_right h')⟩

theorem Patch.one (G : Ground H) : Patch G 1 :=
  ⟨∅,isOpen_empty,Bornology.isBounded_empty,(G.net.alg ∅).one_mem⟩

theorem Patch.eq (p : Patch G U) (q : Patch G V) (hx : Separates G X)
    (h : U X = V X) : U = V := by
  obtain ⟨R,ho,hb,hu⟩ := p
  obtain ⟨S,ho',hb',hv⟩ := q
  have he : op U = op V := by
    refine (hx _ (ho.union ho') (hb.union hb')).ext ?_ ?_ (fun A _ => ?_)
    · rw [VonNeumannAlgebra.commutant_commutant]
      exact G.net.mono subset_union_left hu
    · rw [VonNeumannAlgebra.commutant_commutant]
      exact G.net.mono subset_union_right hv
    exact congrArg (fun x => ⟪A X,x⟫_ℂ) h
  exact LinearIsometryEquiv.ext fun x => DFunLike.congr_fun he x

structure Moves (G : Ground H) (V : Motion H) (F : Point → Point) : Prop where
  cont : Continuous F
  maps : IsOpenMap F
  image : ∀ R, IsOpen R → conjugate V (G.net.alg R) = G.net.alg (F '' R)

theorem Moves.mul (p : Moves G U F) (q : Moves G V L) : Moves G (U*V) (F ∘ L) :=
  ⟨p.cont.comp q.cont,p.maps.comp q.maps,fun R ho => by
    rw [conjugate_mul,q.image _ ho,p.image _ (q.maps _ ho),image_comp]⟩

theorem Moves.patch (p : Moves G V F) (h : Patch G U) : Patch G (V*U*V⁻¹) := by
  obtain ⟨R,ho,hb,hu⟩ := h
  refine ⟨F '' R,p.maps _ ho,(hb.isCompact_closure.image p.cont).isBounded.subset
    (image_mono subset_closure),?_⟩
  rw [← p.image _ ho]
  change V.conjStarAlgEquiv (op U) ∈ _
  rwa [mem_conjugate,StarAlgEquiv.symm_apply_apply]

structure Near (G : Ground H) (X : H) (U V : Motion H) : Prop where
  fixed : U X = X
  patch : Patch G (V*U⁻¹)

theorem Near.mul (p : Near G X U V) (q : Near G X W Z) (h : Moves G V F) :
    Near G X (U*W) (V*Z) where
  fixed := by change U (W X) = X; rw [q.fixed,p.fixed]
  patch := by
    have d := (h.patch q.patch).mul p.patch
    simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using d

theorem Near.compare (p : Near G X U V) (q : Near G X W Z) (hx : Separates G X)
    (h : V X = Z X) : V*U⁻¹ = Z*W⁻¹ := by
  apply p.patch.eq q.patch hx
  have he {Y : Motion H} (hy : Y X = X) : Y.symm X = X :=
    (congrArg Y.symm hy.symm).trans (Y.symm_apply_apply X)
  change V (U.symm X) = Z (W.symm X)
  rw [he p.fixed,he q.fixed,h]

end Fold

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end

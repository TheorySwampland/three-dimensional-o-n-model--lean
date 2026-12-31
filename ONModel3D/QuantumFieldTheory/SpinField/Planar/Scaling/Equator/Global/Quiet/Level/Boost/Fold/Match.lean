module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Fold.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Limit.Pointwise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Fold.Carry

/-! The same spacetime transformation has the same adjoint action on the net, even if its two vacuum implementers differ. -/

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

open Limit

structure Joint (G : Ground H) (Y : ℕ → H) where
  accepts : (Point → Point) → Motion H → Prop
  one : accepts id 1
  mul : ∀ {f g V W}, accepts f V → accepts g W → accepts (f ∘ g) (V*W)
  moves : ∀ {f V}, accepts f V → Moves G V f
  agree : ∀ {f V W}, accepts f V → accepts f W → ∀ n, V (Y n) = W (Y n)
  sep : ∀ n, Separates G (Y n)

variable {Y : ℕ → H} {j : Joint G Y}

def Match (j : Joint G Y) (X : H) (F : Point → Point) (U : Motion H) : Prop :=
  U X = X ∧ ∃ (V : Motion H) (W : ℕ → Motion H), j.accepts F V ∧
    Pointwise W U ∧ ∀ n, Near G (Y n) (W n) V

theorem Match.one (j : Joint G Y) (X : H) : Match j X id 1 := by
  refine ⟨rfl,1,fun _ => 1,j.one,fun _ => tendsto_const_nhds,fun _ => ⟨rfl,?_⟩⟩
  simpa using Patch.one G

theorem Match.mul (p : Match j X F U) (q : Match j X L V) : Match j X (F ∘ L) (U*V) := by
  obtain ⟨hu,u,w,ha,hb,hc⟩ := p
  obtain ⟨hv,v,z,hd,he,hf⟩ := q
  exact ⟨by change U (V X) = X; rw [hv,hu],u*v,fun n => w n * z n,j.mul ha hd,
    hb.mul he,fun n => (hc n).mul (hf n) (j.moves ha)⟩

private theorem cancel (p : Near G X U V) (q : Near G X W Z) (hx : Separates G X)
    (h : V X = Z X) (d : Moves G V F) (e : Moves G Z F) (ha : IsOpen A) :
    conjugate U (𝓜 A) = conjugate W (𝓜 A) := by
  let T := V*U⁻¹
  have he : conjugate T (conjugate U (𝓜 A)) = conjugate T (conjugate W (𝓜 A)) := by
    unfold T
    conv_rhs => rw [p.compare q hx h]
    rw [← conjugate_mul,← conjugate_mul,mul_assoc,inv_mul_cancel,mul_one,mul_assoc,
      inv_mul_cancel,mul_one,planeNet_open _ ha,d.image _ (isOpen_develop ha),
      e.image _ (isOpen_develop ha)]
  have hh := congrArg (conjugate T⁻¹) he
  rwa [conjugate_inv,conjugate_inv] at hh

theorem Match.le (p : Match j X F U) (q : Match j X F V)
    (ha : IsOpen A) : conjugate U (𝓜 A) ≤ conjugate V (𝓜 A) := by
  obtain ⟨-,u,w,ha',hb,hc⟩ := p
  obtain ⟨-,v,z,hd,he,hf⟩ := q
  have he' := he.inv.mul hb
  have hh : conjugate (V⁻¹*U) (𝓜 A) ≤ 𝓜 A := by
    refine he'.closed (.of_forall fun n => ?_)
    rw [conjugate_mul,cancel (hc n) (hf n) (j.sep n) (j.agree ha' hd n)
      (j.moves ha') (j.moves hd) ha,conjugate_inv]
  rw [conjugate_mul,conjugate_le,inv_inv] at hh
  exact hh

theorem Match.relative (p : Match j X F U) (q : Match j X L V)
    {D : Point → Point} (r : Match j X D W) (h : Carries G W D)
    (he : ∀ p, F (D p) = L p) : Carries G (U⁻¹*V) D := by
  have hw := p.mul r
  rw [show F ∘ D = L from funext he] at hw
  intro A B ha hb hs
  rw [conjugate_mul]
  exact (conjugate_mono _ (q.le hw ha)).trans (by
    rw [conjugate_mul,conjugate_inv]
    exact h ha hb hs)

end Fold

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end

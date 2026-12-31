module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Debit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Charge

/-! Pass the second contact rule to the ordinary pressure activity
in the presence of an unchanged exterior linear functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical
open Shield.Frontier.Letter (Anchored)
open Real (exp)

variable {I J X Y A : Type} [CommRing A] [Algebra ℂ A]
    {G : Gas I} {H : Gas X} {S : Finset I} {T : Finset (Finset X)} {P : Finset X}
    {p B t z v r : ℝ} {n : ℕ} {φ : A →ₗ[ℂ] ℂ}

namespace Debit

theorem registered (a : Registration G S H T J) {W : J → A}
    {D : Finset I} {V : I → A} (hx : Exchange G D V (a.original W) φ)
    (hs : ∀ i ∈ a.domain, H.Apart P (a.site i) → a.label i ∈ D)
    {d : J → ℕ} {w : J → ℝ} (hw : ∀ i, 0 ≤ w i) (hz : 0 ≤ z) (hp : 0 ≤ p)
    (ht : t ≤ 1)
    (ha : let E := Translation.Vacuum.over a.domain a.label D
      Anchored E (close H E a.site P) (adjacent H E a.site) w d v (r*n))
    (more : let E := Translation.Vacuum.over a.domain a.label D
      ∀ U ⊆ E, Attached (adjacent H E a.site) (close H E a.site P) U →
        Debit B (n + ∑ i ∈ U, d i) t (p * ∏ i ∈ U, w i) z
          (φ (compatibleProduct (lift G a.label) W U *
            (blocks H).partition (a.result W) (away H T (P ∪ U.biUnion a.site))))) :
    Debit B n (r+t) p z (φ (G.partition V D)) := by
  have he := exchange a W hx hs
  dsimp only at he ha more
  rw [← one_mul z]
  refine Debit.next (c := 1) ha hw zero_le_one hz hp ht ?_ more
  rwa [Complex.ofReal_one,one_mul]

def left (φ : A →ₗ[ℂ] ℂ) (g : A) : A →ₗ[ℂ] ℂ where
  toFun x := φ (g*x)
  map_add' x y := by rw [mul_add,map_add]
  map_smul' c x := by rw [mul_smul_comm,map_smul]; rfl

variable {F : Gas (Atom I)} {rank : I → ℕ} {U : I → Finset Y}
    {N : Y → Finset Y} {d : I → ℕ} {b : ℝ} {a : I → ℂ} {D : Finset I}
    {E : Atom I → Finset (Atom I)} {R : Finset (Atom I)} {w : Atom I → ℝ}

theorem marked (V : I → A) (h : Local G S U N d b a) (hr : Set.InjOn rank ↑S)
    (hd : D ⊆ S) (hf : Tracks G F)
    (he : ∀ i ∈ atoms G S, ∀ j ∈ atoms G S, F.clash i j → j ∈ E i)
    (hl : ∀ i ∈ S, i ∉ D → Sum.inl i ∈ R)
    {c : ℝ} (hc : G.partition a S = (c:ℂ)) (hc' : 0 ≤ c)
    (hw : ∀ i, 0 ≤ w i) (hz : 0 ≤ z) (hp : 0 ≤ p) (ht : t ≤ 1)
    (ha : Anchored (atoms G S) R E w (Spherical.Pressure.Fusion.degree d) v (r*n))
    (more : ∀ Z ⊆ atoms G S, Attached E R Z →
      Debit B (n + ∑ i ∈ Z, Spherical.Pressure.Fusion.degree d i) t (p * ∏ i ∈ Z, w i) z
        (left φ (part G S (entry G rank a (suppress D V)) Z)
          ((blocks F).partition (activity G rank S a V)
            (pieces F (free E R (atoms G S) Z))))) :
    Debit B n (r+t) p (c*z) (φ (G.partition V D)) := by
  refine Debit.next ha hw hc' hz hp ht ?_ more
  rw [h.marked hr hd hf he hl,hc,map_smul,smul_eq_mul,map_sum]
  rfl

end Debit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end

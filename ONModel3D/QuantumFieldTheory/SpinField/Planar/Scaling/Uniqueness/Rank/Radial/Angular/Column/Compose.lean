module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Turn

/-! Two one-spin operations are a single two-point annular word.
The two quarter dilations act on the old word and just one acts on
the inner point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step shrink
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Leg (half pair pair_lt half_twice flip normalized)
open Thermal.Dose.Leg.Insert (site site_radius action action_basis buffer neutral)
open Thermal.Infrared.Replica.Endpoint (field middle column)
open Thermal.Crossing (Spectrum)
open NonGaussian.Pairing (WordBound)

namespace Column

variable {Q : FieldLaw 2} {μ : Spectrum} {i : Fin 3} {k : ℕ} {b : Bool}

def separation (k : ℕ) := shrink * (buffer k * shrink)

def ends (i : Fin 3) (k : ℕ) (b : Bool) : Location :=
  let v := site (pair i).1
  (v,shrink • buffer k • orient i b v)

theorem zone (hk : 0 < buffer k ∧ buffer k < 1/4) :
    0 < separation k ∧ separation k < 1/4 := by
  unfold separation shrink
  constructor <;> linarith only [hk.1,hk.2]

theorem outer (i : Fin 3) (k : ℕ) (b : Bool) :
    radius (ends i k b).1 = 1/2 := site_radius _

theorem inner_radius (i : Fin 3) (b : Bool) (hk : 0 < buffer k) :
    radius (ends i k b).2 = 2 * separation k := by
  dsimp only [ends]
  rw [radius_smul shrink_pos.le,radius_smul hk.le,orient_radius,site_radius]
  unfold separation shrink
  ring

private theorem word_cast {a c : Word} (h : a.length = c.length)
    (hl : a.label = c.label ∘ finCongr h) (hp : a.point = c.point ∘ finCongr h) : a = c := by
  rcases a with ⟨n,l,x,_,_,_⟩
  rcases c with ⟨m,r,y,_,_,_⟩
  change n = m at h
  subst m
  change l = r at hl
  change x = y at hp
  subst r
  subst y
  rfl

theorem word (ht : UnitRadius (buffer k)) (h : Place (separation k) (two (ends i k b)))
    (a : Sheet) (l : Spin.Color a.n) :
    pairWord h a 0 l =
      Buffer.step (site_radius (pair i).1) 0 (reduce ht.1 ht.2
        (move i b (Buffer.step (site_radius (pair i).1) 0 (move i b (a.word l))))) := by
  let v := site (pair i).1
  refine word_cast (show 2+a.n = a.n+2 from Nat.add_comm _ _) (append_two 0 0 l) ?_
  change Fin.append ![v,shrink • buffer k • orient i b v] (separation k • a.z) =
    Fin.cons v (shrink • buffer k •
      (orient i b ∘ (Fin.cons v (shrink • (orient i b ∘ a.z)) : Config 2 (a.n+1)))) ∘
      finCongr (Nat.add_comm 2 a.n)
  have he : (Fin.cons (shrink • buffer k • orient i b v) (separation k • a.z) :
      Config 2 (a.n+1)) = shrink • buffer k •
      (orient i b ∘ (Fin.cons v (shrink • (orient i b ∘ a.z)) : Config 2 (a.n+1))) := by
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.cons_succ,Pi.smul_apply,Function.comp_apply,orient_smul,
        orient_twice,separation,smul_smul]
  rw [append_two,he]

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end

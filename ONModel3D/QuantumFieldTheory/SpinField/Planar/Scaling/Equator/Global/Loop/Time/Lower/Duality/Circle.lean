module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Quarter
import Mathlib.Data.List.OfFn

/-! Assemble the four oriented half paths into one periodic transfer trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Matrix

namespace Quarter

variable {S J : Type} {m n l : ℕ}

/-- The four half-time blocks, in the traversal order of the squared trace. -/
def chain (h : m = n+n+(n+n)) (a b c d : Fin n → S) (i : Fin m) : S :=
  Fin.append (Fin.append a b) (Fin.append c d) (Fin.cast h i)

theorem apply_chain {T : Type} (h : m = n+n+(n+n))
    (f : S → T) (a b c d : Fin n → S) :
    (fun i => f (chain h a b c d i)) =
      chain h (f ∘ a) (f ∘ b) (f ∘ c) (f ∘ d) := by
  subst m
  funext i
  change f (Fin.append (Fin.append a b) (Fin.append c d) i) =
    Fin.append (Fin.append (f ∘ a) (f ∘ b)) (Fin.append (f ∘ c) (f ∘ d)) i
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left,Fin.append_left]
    induction i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,Function.comp_apply]
  | right i =>
    rw [Fin.append_right,Fin.append_right]
    induction i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,Function.comp_apply]

variable [Fintype J] [DecidableEq J]

def series (D : S → Matrix J J ℂ) (a : Fin n → S) (A : Fin n → Matrix J J ℂ) :=
  (List.ofFn fun i => D (a i) * A i).prod

private theorem series_append (D : S → Matrix J J ℂ)
    (a b : Fin n → S) (A B : Fin n → Matrix J J ℂ) :
    series D (Fin.append a b) (Fin.append A B) = series D a A * series D b B := by
  rw [series,List.ofFn_add,List.prod_append]
  simp only [series,Fin.append_left',Fin.append_right]

theorem series_chain (h : m = n+n+(n+n)) (D : S → Matrix J J ℂ)
    (a b c d : Fin n → S) (A B C F : Fin n → Matrix J J ℂ) :
    series D (chain h a b c d) (chain h A B C F) =
      series D a A * series D b B * (series D c C * series D d F) := by
  subst m
  change series D (Fin.append (Fin.append a b) (Fin.append c d))
    (Fin.append (Fin.append A B) (Fin.append C F)) = _
  rw [series_append,series_append,series_append]

def part (P : Matrix J J ℂ) (D : S → Matrix J J ℂ)
    (w : Fin l → S) (V : Fin (l+1) → Matrix J J ℂ) :=
  P * run D w V * P

def masks (h : m = (l+1)+(l+1)+((l+1)+(l+1))) (c : S)
    (x y z w : Fin l → S) : Fin m → S :=
  chain h (Fin.cons (α := fun _ => S) c x) (Fin.cons (α := fun _ => S) c (fun i => y i.rev))
    (Fin.cons (α := fun _ => S) c z) (Fin.cons (α := fun _ => S) c (fun i => w i.rev))

def sequence (h : m = (l+1)+(l+1)+((l+1)+(l+1)))
    (A B C F : Fin (l+1) → Matrix J J ℂ) : Fin m → Matrix J J ℂ :=
  chain h A (fun i => (B i.rev)ᵀ) (fun i => (C i).map (starRingEnd ℂ))
    (fun i => ((F i.rev).map (starRingEnd ℂ))ᵀ)

omit [DecidableEq J] in
private theorem wrap (P U V W Z : Matrix J J ℂ) :
    (P*U*P * (P*V*P) * (P*W*P) * (P*Z*P)).trace =
      (P*P*U * (P*P*V) * (P*P*W * (P*P*Z))).trace := by
  simp only [← mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [mul_assoc]

theorem join (h : m = (l+1)+(l+1)+((l+1)+(l+1)))
    (P : Matrix J J ℂ) (D : S → Matrix J J ℂ) (c : S)
    (hp : Pᵀ = P) (hp' : P.map (starRingEnd ℂ) = P)
    (hd : ∀ s, (D s)ᵀ = D s) (hd' : ∀ s, (D s).map (starRingEnd ℂ) = D s)
    (hc : D c = P*P) (x y z w : Fin l → S) (A B C F : Fin (l+1) → Matrix J J ℂ) :
    (part P D x A * (part P D y B)ᵀ * (part P D z C).map (starRingEnd ℂ) *
      (part P D w F)ᴴ).trace =
    (series D (masks h c x y z w) (sequence h A B C F)).trace := by
  have ht (u : Fin l → S) (V : Fin (l+1) → Matrix J J ℂ) :
      (part P D u V)ᵀ = part P D (fun i => u i.rev) (fun i => (V i.rev)ᵀ) := by
    rw [part,transpose_mul,transpose_mul,hp,turn D hd,part,mul_assoc]
  have hb (u : Fin l → S) (V : Fin (l+1) → Matrix J J ℂ) :
      (part P D u V).map (starRingEnd ℂ) =
        part P D u (fun i => (V i).map (starRingEnd ℂ)) := by
    rw [part,Matrix.map_mul,Matrix.map_mul,hp',bar D hd',part]
  rw [show (part P D w F)ᴴ = ((part P D w F).map (starRingEnd ℂ))ᵀ from rfl,
    hb,hb,ht,ht,masks,sequence,series_chain]
  simp only [part,series,← carry,hc]
  exact wrap P _ _ _ _

end Quarter

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end

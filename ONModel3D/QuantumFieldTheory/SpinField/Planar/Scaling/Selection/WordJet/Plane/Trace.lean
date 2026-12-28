module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed

/-! Assemble two moving expansions over one history. Reversing the
base labels for the second one lets both use the same scalar
single-endpoint moment results. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane

open Finset PowerSeries Thread
open Meet.Sparse
open scoped Classical

def turnPair (P : Meet.Pair) : Meet.Pair :=
  ⟨P.Ω, P.atoms, P.q, P.p, P.right, P.left⟩

def turnMarginal {P : Meet.Pair} (M : Marginal P) : Marginal (turnPair P) where
  data := turnPair M.data
  read := M.read
  maps := M.maps
  law y hy := by
    refine Eq.trans ?_ ((M.law y hy).trans (add_comm _ _))
    refine sum_congr ?_ fun x _ => add_comm _ _
    simp only [turnPair]
    congr

def turn (H : History) : History where
  law := turnPair H.law
  length := H.length
  step i := ⟨turnMarginal (H.step i).joint, turnMarginal (H.step i).prior⟩
  left := H.right
  right := H.left
  l_nonneg := H.r_nonneg
  r_nonneg := H.l_nonneg
  l_path := H.r_path
  r_path := H.l_path

/-- The polynomial variable follows the unscaled target ray. The
outer series is in total degree and does not depend on the cutoff. -/
structure Trace (H : History) where
  full : H.law.Ω → ℕ → Form
  added : ∀ i, (H.step i).joint.data.Ω → Form
  near : ∀ i, (H.step i).prior.data.Ω → Form
  start : ∀ x ∈ H.law.atoms, full x 0 = 1

namespace Trace

variable {H : History} (z : Trace H)

def rows (x : H.law.Ω) : Chain Form :=
  ⟨z.full x, fun i => z.added i ((H.step i).joint.read x),
    fun i => z.near i ((H.step i).prior.read x)⟩

def ray (t : ℝ) : Fixed.Axis H where
  full x i := sample t (z.full x i)
  added i x := sample t (z.added i x)
  near i x := sample t (z.near i x)
  start x hx := by rw [z.start _ hx, map_one]

def path (v : Fixed.Axis (turn H)) (a : ℝ) : Thread.Path H where
  first x i := pack a (z.full x i)
  second := v.full
  joint i := ⟨fun x => pack a (z.added i x), v.added i⟩
  prior i := ⟨fun x => pack a (z.near i x), v.near i⟩
  first_zero x hx := by rw [z.start _ hx, map_one]
  second_zero := v.start

theorem ray_rows (t : ℝ) (x : H.law.Ω) :
    (z.ray t).rows x = mapChain (sample t) (z.rows x) := rfl

theorem path_source (v : Fixed.Axis (turn H)) (a : ℝ) (x : H.law.Ω) :
    (z.path v a).source x = mapChain (pack a) (z.rows x) := rfl

theorem path_target (v : Fixed.Axis (turn H)) (a : ℝ) (x : H.law.Ω) :
    (z.path v a).target x = v.rows x := rfl

end Trace
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane

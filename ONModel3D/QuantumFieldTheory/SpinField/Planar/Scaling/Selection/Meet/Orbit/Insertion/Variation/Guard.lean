module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Normal

/-! A common deletion gives one of two estimates. Two interior
tests may be read in the common smaller volume. If the second test
is outside the gap, the connected reading is rapidly small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Restart.Layer (potential potential_zero)

variable {ι : Type*} {h : Row ι hk}

variable [DecidableEq ι] {i : Fin (k+1)} {R : Finset (Fin (k+1))}
    {f g : ℕ → regular hk}

def cut (s : Stage ι hk) (e : Estimates hk) (h₀ : h 0 = 0) (R : Finset (Fin (k+1))) :=
  exponential e (s.masked h R) (s.masked_zero h₀ R)

def central (e : Estimates hk) (h₀ : h 0 = 0) (R : Finset (Fin (k+1))) (i : Fin (k+1)) :=
  exponential e (common h R i) (common_zero h₀ R i)

omit [DecidableEq ι] in
theorem partial_bound (s : Stage ι hk) (hh : Homogeneous q) (e : Estimates hk)
    (h₀ : h 0 = 0) (R : Finset (Fin (k+1))) :
    RowBound (cut s e h₀ R) := by
  refine moderate_entry e (s.masked_zero h₀ R) (fun d => ?_)
  exact (s.bound d).add (sumAt_moderate hk hh (h d) (r := Geometry.scale k)
    (.of_forall (s.subset R)))

theorem shared (s : Stage ι hk) (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (hi : i ∈ R) (hi' : Early i) (hf : Moderate f) (hf' : Inside (innerBox r i) f)
    (hg : Moderate g) (hg' : Inside (innerBox r i) g) (d : ι →₀ ℕ) :
    Close (bracket (cut s e h₀ R) s.window f g d)
      (bracket (central e h₀ R i) (middleBox i) f g d) := by
  have hc {v : ℕ → regular hk} (hv : Moderate v) (hv' : Inside (innerBox r i) v) :=
    he.separate (s.fits i) (s.masked_zero h₀ R) (s.exterior_zero h₀ R i) (common_zero h₀ R i)
      (s.split h R i) (s.exterior_bound hh h R i) (Stage.common_bound hh h R i)
      (common_support h R i) (s.exterior_away h hi hi') hv hv'
  have hw := partial_bound s hh e h₀ R
  let w := cut s e h₀ R
  let z := central e h₀ R i
  exact (hc (hf.product hg) (hf'.times hg') d).sub (Close.sum (antidiagonal d)
    (fun a => productSeq (response w s.window f a.1) (response w s.window g a.2))
    (fun a => productSeq (response z (middleBox i) f a.1) (response z (middleBox i) g a.2))
    (fun a _ => (hc hf hf' _).product (hc hg hg' _)
      (moderate_response s.window hw hf a.1) (moderate_response s.window hw hg a.2)))

theorem divided (s : Stage ι hk) (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (hi : i ∈ R) (hi' : Early i) (hf : Moderate f) (hf' : Inside (innerBox r i) f)
    (hg : Moderate g) (hg' : Away i g) (d : ι →₀ ℕ) :
    Small (bracket (cut s e h₀ R) s.window f g d) :=
  disconnected he (s.fits i)
    (split_weight e (s.masked_zero h₀ R) (s.exterior_zero h₀ R i)
      (common_zero h₀ R i) (s.split h R i))
    (moderate_entry e (s.exterior_zero h₀ R i) (s.exterior_bound hh h R i))
    (moderate_entry e (common_zero h₀ R i) (Stage.common_bound hh h R i))
    (inner_weight e (common_zero h₀ R i) (common_support h R i))
    (away_weight e (s.exterior_zero h₀ R i) (s.exterior_away h hi hi')) hf hf' hg hg' d

theorem degree (s : Stage ι hk) (e : Estimates hk) (h₀ : h 0 = 0) (k : ℕ)
    (f g : ℕ → regular hk) (d : ι →₀ ℕ) (n : ℕ) :
    Degree d.degree (fun R : Finset (Fin (k+1)) => bracket (cut s e h₀ R) s.window f g d n) := by
  refine (s.degree e h₀ k (times (f n) (g n)) d n).sub
    (Degree.sum (antidiagonal d) (fun x R =>
      times (read (cut s e h₀ R n) (s.window n) (f n) x.1)
        (read (cut s e h₀ R n) (s.window n) (g n) x.2)) ?_)
  intro x hx
  have hm := (s.degree e h₀ k (f n) x.1 n).times (s.degree e h₀ k (g n) x.2 n)
  rw [← map_add,mem_antidiagonal.mp hx] at hm
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end

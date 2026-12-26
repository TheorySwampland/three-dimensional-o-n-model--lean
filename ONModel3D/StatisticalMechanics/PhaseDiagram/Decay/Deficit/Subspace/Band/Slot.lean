module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mirror.Factor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Mirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small.Rows

/-! The admissible dyadic factors of the mixed fine vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory

variable {A ε b : ℝ} {R r k f : ℕ} {p : ℤ} {M : Mesh A R r p ε}

namespace Mesh

variable (M : Mesh A R r p ε)

/-- Complete cells on the chosen layer for each ordinary slot. The exceptional
slots are allowed the entire completed far region. -/
def region (T : Finset (Fin f)) (l : Fin f → Fin M.B) (e : Fin f) : Finset Site :=
  if e ∈ T then M.far else M.S (l e)

def initial (T : Finset (Fin f)) (l : Fin f → Fin M.B) (e : Fin f) : ℕ :=
  if e ∈ T then M.g else M.d (l e)

abbrev Position (T : Finset (Fin f)) (l : Fin f → Fin M.B) :=
  ↥(Fintype.piFinset (M.region T l))

theorem initial_pos (T : Finset (Fin f)) (l : Fin f → Fin M.B) (e) : 1 ≤ M.initial T l e := by
  unfold initial
  split
  · exact M.scales.first
  · exact M.side_pos _

theorem initial_le (T : Finset (Fin f)) (l : Fin f → Fin M.B) (e) :
    M.initial T l e ≤ M.W := by
  unfold initial
  split
  · exact M.scales.le
  · exact (M.side_le_width _).trans (M.depths _).2

theorem initial_pow (T : Finset (Fin f)) (l : Fin f → Fin M.B) (e) :
    ∃ m : ℕ, M.initial T l e = 2^m := by
  unfold initial
  split
  · exact ⟨_, M.scales.first_eq.symm⟩
  · exact M.side_power _

theorem region_full (T : Finset (Fin f)) (l : Fin f → Fin M.B) (e)
    (x) (hx : x ∈ M.region T l e) : cell (origin p) (M.initial T l e) x ⊆ M.region T l e := by
  unfold region initial at *
  split_ifs at * with he
  · exact M.far_full _ hx
  · exact M.full _ _ hx

theorem region_range (T : Finset (Fin f)) (l : Fin f → Fin M.B) (e) :
    M.region T l e ⊆ front₀ p M.g R R := by
  unfold region
  split
  · exact M.far_range
  · intro x hx
    have h := mem_front₀.mp (M.range _ hx)
    have hw := M.depths (l e)
    have hs := M.scales.small
    rw [mem_front₀]
    omega

theorem region_front (T : Finset (Fin f)) (l : Fin f → Fin M.B) (e) (x)
    (hx : x ∈ M.region T l e) : p ≤ x 0 := by
  have h := (mem_front₀.mp (M.region_range _ _ _ hx)).1
  omega

end Mesh

/-- A product of dyadic bands, allowing a final low-frequency projection only
on the exceptional inputs. No dimension restriction has yet been imposed. -/
structure Band (M : Mesh A R r p ε) (k : ℕ) (b : ℝ) (T : Finset (Fin f))
    (l : Fin f → Fin M.B) where
  d : Fin f → ℕ
  H : Fin f → Site → Site → ℝ
  divides : ∀ e, d e ∣ M.initial T l e
  estimate : ∀ e x y, |H e x y| ≤ 9*b/(d e:ℝ)^3
  kind : ∀ e, High (origin p) (d e) k (9*b) (H e) ∨
    (e ∈ T ∧ d e = M.g ∧ Low (origin p) (d e) k (9*b) (H e))

namespace Band

variable {T : Finset (Fin f)} {l : Fin f → Fin M.B} (D : Band M k b T l)

theorem local_row (e) : Local (origin p) (D.d e) (9*b) (D.H e) :=
  (D.kind e).elim High.toLocal fun h => h.2.2.toLocal

theorem positive (e) : 1 ≤ D.d e := (D.local_row e).side

theorem le (e) : D.d e ≤ M.initial T l e :=
  Nat.le_of_dvd (M.initial_pos T l e) (D.divides e)

theorem le_radius (e) : D.d e ≤ R :=
  (D.le e).trans ((M.initial_le T l e).trans M.scales.W_le)

theorem full (e) (x) (hx : x ∈ M.region T l e) :
    cell (origin p) (D.d e) x ⊆ M.region T l e :=
  full_divisor (M.region_full T l e) (M.initial_pos T l e) (D.divides e) x hx

theorem narrow (e) (he : 8 * D.d e ≤ M.g) : High (origin p) (D.d e) k (9*b) (D.H e) := by
  refine (D.kind e).resolve_right fun h => ?_
  have := h.2.1
  have := M.scales.first
  omega

theorem ordinary (e) (he : e ∉ T) :
    High (origin p) (D.d e) k (9*b) (D.H e) ∧ D.d e ≤ M.d (l e) ∧
      M.region T l e ⊆ M.S (l e) ∧
      ∀ x ∈ M.region T l e, cell (origin p) (D.d e) x ⊆ M.region T l e := by
  refine ⟨(D.kind e).resolve_right (fun h => he h.1), ?_, ?_, D.full e⟩
  · simpa only [Mesh.initial, ite_eq_right he] using D.le e
  · simp only [Mesh.region, ite_eq_right he, Subset.rfl]

theorem exceptional (hb : 1 ≤ b) (e) :
    Local (origin p) (D.d e) (9*b) (D.H e) ∧ (D.d e:ℝ) ≤ 9*b*M.W ∧
      M.region T l e ⊆ front₀ p M.g R R ∧
      ∀ x ∈ M.region T l e, cell (origin p) (D.d e) x ⊆ M.region T l e :=
  ⟨D.local_row e, (Nat.cast_le.mpr ((D.le e).trans (M.initial_le T l e))).trans
    (le_mul_of_one_le_left (by positivity) (by linarith)), M.region_range T l e, D.full e⟩

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The random vector on this product of bands. -/
def table (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (y : M.Position T l) :=
  Mirror.Small.reading i j ν R (fun _ => origin p) D.d D.H y.val

theorem front (y : M.Position T l) : Front p (D.table i j ν y) :=
  ⟨Mirror.Small.reading_continuous,
    Mirror.Small.reading_support (M.region_front T l) D.full y.property⟩

theorem pair_eq (σ : SpinConfiguration N) :
    Table.Moment.pair (fun σ y => D.table i j ν y σ) (σ, flip p σ) =
      Mirror.paired i j ν R p (M.region T l) (fun _ => origin p) D.d D.H σ :=
  sum_coe_sort (Fintype.piFinset (M.region T l)) (fun y =>
    Mirror.Small.reading i j ν R (fun _ => origin p) D.d D.H y σ *
      Mirror.Small.reading i j ν R (fun _ => origin p) D.d D.H y (flip p σ))

end Band

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end

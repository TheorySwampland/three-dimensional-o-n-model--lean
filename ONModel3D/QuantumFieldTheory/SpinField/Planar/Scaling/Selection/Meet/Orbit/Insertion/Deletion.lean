module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Degree

/-! At total degree d the formal Gibbs response reads at most d
deletion flags in each summand. Consequently every response can be
reconstructed from responses with a genuine empty shell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk}

variable {I : Type*} {m l : ℕ} {F G : Finset I → regular hk}

theorem left_add (x y z : regular hk) : times (x+y) z = times x z + times y z := by
  rw [times_comm]
  exact (map_add (multiply z) _ _).trans (congrArg₂ (· + ·) (times_comm _ _) (times_comm _ _))

theorem Degree.times (h : Degree m F) (g : Degree l G) :
    Degree (m+l) (fun S => times (F S) (G S)) :=
  h.combine g _ left_add (fun x => map_add (multiply x))

theorem Degree.linear (h : Degree m F) (L : Module.End ℝ (regular hk)) :
    Degree m (fun S => L (F S)) := h.map L (map_add L)

theorem entry_degree (e : Estimates hk) (h : Finset I → (ι →₀ ℕ) → regular hk)
    (h0 : ∀ V, h V 0 = 0) (hh : ∀ d, Degree d.degree (fun V => h V d)) :
    ∀ d, Degree d.degree (fun V => (boltzmann e (h V) (h0 V)).entry d) := by
  refine boltzmann_induction e h h0 (fun d f => Degree d.degree f)
    (Degree.const _ _) (fun _ => Degree.const _ 0) (fun _ _ _ => Degree.add)
    (fun a b f g hf hg => ?_) (fun d c f hf => hf.map (c • ·) (smul_add c)) hh
  rw [map_add]
  exact hf.times hg

theorem read_degree (w : Finset I → Density ι e)
    (hw : ∀ d, Degree d.degree (fun V => (w V).entry d))
    (S : Finset Site) (f : regular hk) (d : ι →₀ ℕ) :
    Degree d.degree (fun V => read (w V) S f d) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    simp_rw [recursion _ _ _ d]
    refine Degree.sub (((hw d).map (fun x => times x f)
      (fun x y => left_add x y f)).linear (finite_step e S))
      (Degree.sum (earlier d) (fun x V =>
        times (finite_step e S ((w V).entry x.1)) (read (w V) S f x.2)) ?_)
    intro x hx
    obtain ⟨ha,hb⟩ := earlier_mem hx
    have he := ((hw x.1).linear (finite_step e S)).times (ih x.2 hb)
    rwa [← map_add,ha] at he

theorem vanish (e : Estimates hk) (h : Finset I → (ι →₀ ℕ) → regular hk)
    (h0 : ∀ V, h V 0 = 0) (hh : ∀ d, Degree d.degree (fun V => h V d))
    (S : Finset Site) (f : regular hk) (d : ι →₀ ℕ)
    (U : Finset I) (hu : d.degree < U.card) :
    ∑ V ∈ U.powerset, ((-1:ℤ)^V.card) • read (boltzmann e (h V) (h0 V)) S f d = 0 :=
  (read_degree _ (entry_degree e h h0 hh) S f d).alternating U hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

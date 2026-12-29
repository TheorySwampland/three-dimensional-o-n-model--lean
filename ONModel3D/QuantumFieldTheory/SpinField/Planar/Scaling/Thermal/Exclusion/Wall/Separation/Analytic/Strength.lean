module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Quotient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Letter

/-! First and mixed second increments of an angular table are again
tables of uniformly priced local letters. A repeated increment of one
letter is bounded before taking either limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

open Filter
open scoped Topology
open Stress.Fixed (Observable)
open QFTInfra.LatticeMaximalCorrelation (incr shift_smul)

variable {ι κ : Type*} {l : Filter ι} {f : Filter κ} {N : ι → ℕ} {a : κ → ℝ}
    {m n : ℕ} {X : ι → Fin m → Observable} {Y : ι → Observable}

def Priced (l : Filter ι) (N : ι → ℕ) (Y : ι → Observable) :=
  ∃ (p : ℕ) (C : ℝ), 0 < C ∧ Widths l N p C Y

theorem Priced.extend (h : Priced l N Y) (f : Filter κ) :
    Priced (f.curry l) (fun z => N z.2) (fun z => Y z.2) := by
  obtain ⟨p,C,hc,hp⟩ := h
  exact ⟨p,C,hc,fun s hs hu => eventually_curry_iff.mpr (.of_forall fun _ => hp s hs hu)⟩

theorem edge_mem (e : Fin n ≃ Fin m × Fin 3) (w : ℕ) (i : Fin n) :
    edge e w i ∈ QFTModel.ONModel3D.box w := by
  rw [Critical.mem_box_norm,edge,Pi.norm_single,Int.norm_natCast]

def letters (e : Fin n ≃ Fin m × Fin 3) (w : ℕ) (b : ℝ) (X : Fin m → Observable)
    (i : Fin n) := letter X (e i).1 (edge e w i) b

theorem first_price (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hs : Tendsto a f (𝓝 0)) (ha : ∀ᶠ j in f, 0 < a j)
    (hX : ∀ k, Priced l N (fun i => X i k))
    (e : Fin n ≃ Fin m × Fin 3) (i : Fin n) (k : Fin m) :
    Priced (f.curry l) (fun z => N z.2) (fun z =>
      letters e ⌊a z.1*N z.2⌋₊ (a z.1)⁻¹ (X z.2) i k) := by
  by_cases hk : k = (e i).1
  · subst k
    obtain ⟨p,C,hc,hp⟩ := hX (e i).1
    obtain ⟨B,hB,hb⟩ := hp.quotient ht hn hc hs ha 1
      (fun j t => [edge e ⌊a j*N t⌋₊ i]) (.of_forall fun j => .of_forall fun t =>
        ⟨rfl,by simp [edge_mem]⟩)
    refine ⟨p+1,B,hB,?_⟩
    simpa only [letters,letter,Function.update_self,pow_one,jumps] using hb
  simp only [letters,letter,Function.update_of_ne hk]
  exact (hX k).extend f

theorem second_price (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hs : Tendsto a f (𝓝 0)) (ha : ∀ᶠ j in f, 0 < a j)
    (hX : ∀ k, Priced l N (fun i => X i k))
    (e : Fin n ≃ Fin m × Fin 3) (i j : Fin n) (k : Fin m) :
    Priced (f.curry l) (fun z => N z.2) (fun z =>
      letters e ⌊a z.1*N z.2⌋₊ (a z.1)⁻¹
        (letters e ⌊a z.1*N z.2⌋₊ (a z.1)⁻¹ (X z.2) i) j k) := by
  by_cases hk : k = (e j).1
  · subst k
    by_cases he : (e j).1 = (e i).1
    · obtain ⟨p,C,hc,hp⟩ := hX (e i).1
      obtain ⟨B,hB,hb⟩ := hp.quotient ht hn hc hs ha 2
        (fun b t => [edge e ⌊a b*N t⌋₊ j,edge e ⌊a b*N t⌋₊ i])
        (.of_forall fun b => .of_forall fun t => ⟨rfl,by simp [edge_mem]⟩)
      refine ⟨p+2,B,hB,?_⟩
      simp only [letters,letter,Function.update_self,he,incr,shift_smul,← smul_sub,
        smul_smul,← sq]
      exact hb
    simpa only [letters,letter,Function.update_self,Function.update_of_ne he] using
      first_price ht hn hs ha hX e j (e j).1
  simp only [letters,letter,Function.update_of_ne hk]
  exact first_price ht hn hs ha hX e i k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Cap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.StatisticalMechanics.FiniteDLR

/-! Exchange two finite source supports without changing their
joint weight. This puts the near source at the low end of the
time interval for the slab domination estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall (vacuum Pair)
open Thermal.Exclusion.Wall.Separation (fieldMeasure)
open Thermal.Exclusion.Wall.Separation.Patch (Valid Spin Reading Dominates)
open Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
open Stress.Fixed.Shell.Slide (Local lower upper ratioCost)
open scoped Topology Classical

variable {ι : Type} {l : Filter ι} {P : ι → Pair} {D : ι → Set Site}
    {N r n : ι → ℕ} {a b c d e : ι → ℤ} {x y : ι → Site} {B : ℝ} {q : ℕ}

private theorem outside_neighborhood {p : Pair} {E : Finset Site} (h : (E : Set Site) ⊆ (p.D : Set Site)ᶜ) :
    (p.A : Set Site) ⊆ (neighborhood E : Set Site)ᶜ := by
  intro z hz he
  rcases Finset.mem_union.mp he with he|he
  · exact h he (p.nested (subset_neighborhood _ hz))
  rcases Finset.mem_union.mp he with he|he
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have hh := endpoints_mem (mem_incident.mpr (Or.inl hz : i.1 ∈ p.A ∨ target i ∈ p.A))
    exact (mem_incident.mp hi).elim (fun h' => h h' (p.nested hh.1)) (fun h' => h h' (p.nested hh.2))
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  have hh := endpoints_mem (mem_incident.mpr (Or.inr hz : i.1 ∈ p.A ∨ target i ∈ p.A))
  exact (mem_incident.mp hi).elim (fun h' => h h' (p.nested hh.1)) (fun h' => h h' (p.nested hh.2))

def swap (p : Pair) := if h : ∃ q : Pair, q.X = p.Y ∧ q.Y = p.X then h.choose else p

private theorem swap_valid {p : Pair} {A : Set Site} (h : Local A p.Y) :
    (swap p).X = p.Y ∧ (swap p).Y = p.X := by
  obtain ⟨hb,E,he,_,hy⟩ := h
  have h₀ : DependsOn p.Y (he.toFinset : Set Site) := by rwa [Set.Finite.coe_toFinset]
  obtain ⟨_,F,hf,hs,hY⟩ := Local.of_finite hb h₀ p.far
  have h₁ : DependsOn p.Y (hf.toFinset : Set Site) := by rwa [Set.Finite.coe_toFinset]
  have h₂ : (hf.toFinset : Set Site) ⊆ (p.D : Set Site)ᶜ := by rwa [Set.Finite.coe_toFinset]
  have h₃ : ∃ q : Pair, q.X = p.Y ∧ q.Y = p.X :=
    ⟨⟨hf.toFinset,neighborhood hf.toFinset,Finset.Subset.refl _,p.Y,p.X,h₁,
      p.near.mono (outside_neighborhood h₂),p.far_nonneg,p.near_nonneg⟩,rfl,rfl⟩
  rw [swap,dite_eq_left h₃]
  exact h₃.choose_spec

private theorem swap_measure (p : Pair) : fieldMeasure (swap p) = fieldMeasure p := by
  unfold swap
  split
  · rename_i h
    have he : h.choose.source = p.source := by
      funext σ
      rw [Pair.source,Pair.source,h.choose_spec.1,h.choose_spec.2,mul_comm]
    apply Subtype.ext
    change vacuum.withDensity (ENNReal.ofReal ∘ h.choose.source) = _
    rw [he]
    rfl
  rfl

def Paid (l : Filter ι) (P : ι → Pair) (r : ι → ℕ) (B : ℝ)
    (x y : ι → Site) : Prop :=
  ∀ᶠ i in l, AtSite (r i) B (x i) (P i).X ∧ AtSite (r i) B (y i) (P i).Y

def Controlled (l : Filter ι) (P : ι → Pair) (D : ι → Set Site) : Prop :=
  Dominates l D (fun _ => vacuum) (fun i => (fieldMeasure (P i)).toMeasure)

theorem Paid.slab (hp : Paid l P r B x y) (hb : 0 < B) (hr : Tendsto r l atTop)
    (hn : Tendsto n l atTop)
    (hg : ∀ᶠ i in l, x i 2 + 32*r i ≤ a i ∧ e i + 32*r i ≤ y i 2)
    (hs : ∀ᶠ i in l, Clearance (a i) (b i) (d i) (e i) (n i))
    (hd : ∀ᶠ i in l, (D i).Finite ∧ D i ⊆ upper 2 (b i) ∩ lower 2 (d i))
    (hf : ∀ᶠ i in l, D i ⊆ lower 1 (c i) ∧
      c i + 32*r i ≤ (q*n i:ℕ) + x i 1 ∧ c i + 32*r i ≤ (q*n i:ℕ) + y i 1) :
    Controlled l P D := by
  have hl : ∀ᶠ i in l, Loaded 2 (a i) (e i) (x i) (y i) (r i) B (swap (P i)) := by
    filter_upwards [hp,hg] with i hi hi'
    obtain ⟨h₁,h₂⟩ := swap_valid (p := P i) (hi.2.high (i := 2) (c := e i) (by omega))
    exact ⟨h₂.symm ▸ hi.1,h₁.symm ▸ hi.2,hi'.1,hi'.2⟩
  simpa only [Controlled,swap_measure] using compact_slab Current.bounded_twist
    (by decide : (2:Fin 3) ≠ 1) hb hr hn hl hs hd hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Choice

/-! Uniformize an estimate on all diverging selected depths without assuming the outer filter is sequential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe

open Finset Filter Real
open scoped Topology Classical

variable {l L : Filter ℕ} {T j : ℕ → ℕ}

def Varies (l : Filter ℕ) (T : ℕ → ℕ) (P : ℕ → ℕ → ℕ → Prop) :=
  ∀ L : Filter ℕ, L ≤ l → ∀ j : ℕ → ℕ, Tendsto j L atTop → (∀ᶠ s in L, j s ≤ T s) →
    ∃ C : ℕ, ∀ᶠ s in L, P C s (j s)

theorem bounded (l : Filter ℕ) (v : ℕ → ℕ)
    (h : ∀ᶠ _ in l ⊓ comap v atTop, False) :
    ∃ D : ℕ, ∀ᶠ s in l, v s < D := by
  obtain ⟨S,hS,U,hU,hb⟩ := mem_inf_iff.mp h
  obtain ⟨D,hD⟩ := eventually_atTop.mp (eventually_comap.mp hU)
  refine ⟨D,?_⟩
  filter_upwards [hS] with s hs
  apply lt_of_not_ge
  intro hh
  have he : s ∈ S ∩ U := ⟨hs,hD (v s) hh s rfl⟩
  rw [← hb] at he
  exact he

theorem uniform {P : ℕ → ℕ → ℕ → Prop} (hm : ∀ s i, Monotone fun c => P c s i)
    (h : Varies l T P) : ∃ D : ℕ, ∀ᶠ s in l, ∀ i ∈ Icc D (T s), P D s i := by
  let L := l ⊓ comap (worst T P) atTop
  obtain ⟨j,hj⟩ := Probe.choose T P
  have hw : Tendsto (worst T P) L atTop := tendsto_comap.mono_left inf_le_right
  have hh := (hw.eventually_ge_atTop 1).mono hj
  obtain ⟨C,hC⟩ := h L inf_le_left j
    (tendsto_atTop_mono' L (hh.mono fun _ hs => hs.1) hw) (hh.mono fun _ hs => hs.2.1)
  have hb : ∀ᶠ _ in L, False := by
    filter_upwards [hw.eventually_ge_atTop C,hh,hC] with s hs hs' hc
    exact hs'.2.2 (hm _ _ hs hc)
  obtain ⟨D,hD⟩ := bounded l _ hb
  refine ⟨D,?_⟩
  filter_upwards [hD] with s hs i hi
  exact Classical.byContradiction fun hn => hs.not_ge (worst_ge T P ⟨i,hi,hn⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Record

/-! One endpoint per active end component, before observing the central bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Classical
variable {A : Finset Site} {s L : ℕ} {ω ρ : BondState A} {i : Fin 2} {x y z : Site}

def cluster (ρ : BondState A) (i : Fin 2) (r : ℕ) (x : Site) : Finset Site :=
  (cubeWall r).filter fun y => connected ρ i x y

def endpoint (ρ : BondState A) (i : Fin 2) (r : ℕ) (x : Site) : Site :=
  if h : (cluster ρ i r x).Nonempty then h.choose else 0

theorem endpoint_mem {r : ℕ} (hx : x ∈ cubeWall r) :
    endpoint ρ i r x ∈ cubeWall r ∧ connected ρ i x (endpoint ρ i r x) := by
  have h : (cluster ρ i r x).Nonempty :=
    ⟨x, Finset.mem_filter.mpr ⟨hx, refl _ _ _⟩⟩
  rw [endpoint, dite_eq_left h]
  exact Finset.mem_filter.mp h.choose_spec

theorem endpoint_eq {r : ℕ} (h : connected ρ i x y) :
    endpoint ρ i r x = endpoint ρ i r y := by
  have he : cluster ρ i r x = cluster ρ i r y := by
    ext z
    simp only [cluster, Finset.mem_filter]
    exact and_congr_right fun _ => ⟨fun h' => trans (symm h) h', trans h⟩
  rw [endpoint, endpoint, he]

/-- Representatives on the first wall of the distinct recorded components
meeting both walls. -/
def active (ρ : BondState A) (i : Fin 2) (r R : ℕ) : Finset Site :=
  ((cubeWall r).filter fun x => ∃ z ∈ cubeWall R, connected ρ i x z).image (endpoint ρ i r)

theorem active_mem {r R : ℕ} (hx : x ∈ cubeWall r)
    (hz : ∃ z ∈ cubeWall R, connected ρ i x z) :
    endpoint ρ i r x ∈ active ρ i r R :=
  Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hz⟩, rfl⟩

theorem active_distinct {r R : ℕ} (hx : x ∈ active ρ i r R)
    (hy : y ∈ active ρ i r R) (h : connected ρ i x y) : x = y := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  exact endpoint_eq (trans (endpoint_mem (Finset.mem_filter.mp ha).1).2
    (trans h (symm (endpoint_mem (Finset.mem_filter.mp hb).1).2)))

theorem active_reaches {r R : ℕ} (hx : x ∈ active ρ i r R) :
    x ∈ cubeWall r ∧ ∃ z ∈ cubeWall R, connected ρ i x z := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨he, z, hz, h⟩ := Finset.mem_filter.mp ha
  exact ⟨(endpoint_mem (ρ := ρ) (i := i) he).1, z, hz, trans (symm (endpoint_mem he).2) h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end

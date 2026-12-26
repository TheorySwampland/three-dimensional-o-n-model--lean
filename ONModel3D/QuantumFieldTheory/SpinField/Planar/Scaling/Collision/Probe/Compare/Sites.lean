module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Bound

/-! A marked site contributes opposite signs to different replicas.
Consequently only distinct probe positions require a distance bound
in the comparison of the marked readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Collision.Projection (Sites probeSites)
open NonGaussian.Harmonic.Spatial (point)

variable {W : Peak.Windows} {n : ℕ} {δ η : ℝ} {i j k : Site}

theorem mark_sites (hi : i ∈ probeSites W n) (c : Bool) :
    Sites W n δ [(c,i)] [(!c,i)] :=
  ⟨by simp [hi], by simp [hi], by simp⟩

theorem dipole_sites (hi : i ∈ probeSites W n) (hj : j ∈ probeSites W n)
    (hij : δ ≤ dist (point n i) (point n j)) (c d : Bool) :
    Sites W n δ [(c,i)] [(d,j)] :=
  ⟨by simp [hi], by simp [hj], by simp [hij]⟩

theorem double_sites (hi : i ∈ probeSites W n) (hj : j ∈ probeSites W n)
    (hij : δ ≤ dist (point n i) (point n j)) :
    Sites W n δ [(true,i),(false,i)] [(true,j),(false,j)] :=
  ⟨by simp [hi], by simp [hj], by simp [hij]⟩

theorem pair_sites (hi : i ∈ probeSites W n) (hj : j ∈ probeSites W n)
    (hij : δ ≤ dist (point n i) (point n j)) (c d : Bool) :
    Sites W n δ [(c,i),(d,j)] [(!c,i),(!d,j)] := by
  have hji := hij.trans_eq (dist_comm _ _)
  exact ⟨by simp [hi, hj], by simp [hi, hj], by simp [hij, hji]⟩

private theorem dist_of_not_near (hi : i ∈ probeSites W n) (hj : j ∈ probeSites W n)
    (h : (i,j) ∉ near W n η) : η < dist (point n i) (point n j) :=
  lt_of_not_ge fun he => h (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, he⟩)

theorem triple_sites (hδη : δ ≤ η) (h : (i,j,k) ∈ far W n η) (c d e : Bool) :
    Sites W n δ [(c,i),(d,j),(e,k)] [(!c,i),(!d,j),(!e,k)] := by
  classical
  obtain ⟨hmem, hs⟩ := Finset.mem_filter.mp h
  obtain ⟨hi, htail⟩ := Finset.mem_product.mp hmem
  obtain ⟨hj, hk⟩ := Finset.mem_product.mp htail
  have hij := hδη.trans (dist_of_not_near hi hj hs.1).le
  have hik := hδη.trans (dist_of_not_near hi hk hs.2.1).le
  have hjk := hδη.trans (dist_of_not_near hj hk hs.2.2).le
  have hji := hij.trans_eq (dist_comm _ _)
  have hki := hik.trans_eq (dist_comm _ _)
  have hkj := hjk.trans_eq (dist_comm _ _)
  exact ⟨by simp [hi, hj, hk], by simp [hi, hj, hk], by simp [hij, hik, hjk, hji, hki, hkj]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

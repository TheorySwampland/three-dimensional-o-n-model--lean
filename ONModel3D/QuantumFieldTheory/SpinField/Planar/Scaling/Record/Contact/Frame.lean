module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Separation

/-! Only intersections of read prefixes are retained when the
middle is replaced. All small boxes containing one isolated
meeting pass this outer test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Thermal.Length Critical
open scoped Classical

variable {N j t s δ : ℕ} {u v : Leg N} {p x z : Site} {r R : ℝ} {V : Annulus}

@[expose] def Frame (z : Site) (s δ : ℕ) (U W : Set Site) : Prop :=
  ∀ p ∈ U ∩ W, dist p z ≤ (s:ℝ)/2 → dist p z ≤ 5*δ

@[expose] def Admitted (V : Annulus) (j : ℕ) (z : Site) (u : Leg N) : Prop :=
  u.1 ∈ ends V.a V.A j z

@[expose] def Nearby (V : Annulus) (j : ℕ) (x : Site) (u : Leg N) : Prop :=
  u.1 ∈ ends (V.a/2) (V.A+V.a/2) j x

@[expose] def Detected (V : Annulus) (j t s δ : ℕ) (R : ℝ) (z : Site) (u v : Leg N) : Prop :=
  visit V.a V.A j t z u = 1 ∧ visit V.a V.A j t z v = 1 ∧
    Frame z s δ (outer z R u) (outer z R v)

private theorem move {a A b B : ℝ} {e : Site × Site}
    (h : e ∈ ends b B j p) (hx : ‖p-z‖ ≤ r)
    (hl : a * 2^j + r ≤ b * 2^j) (hr : B * 2^j + r ≤ A * 2^j) :
    e ∈ ends a A j z := by
  have he (y : Site) (hy : ‖y-p‖ ∈ Set.Icc (b * 2^j) (B * 2^j)) :
      ‖y-z‖ ∈ Set.Icc (a * 2^j) (A * 2^j) := by
    have hs := dist_triangle_right y p z
    have ht := dist_triangle y p z
    simp only [dist_eq_norm] at hs ht
    exact ⟨by linarith only [hs,hx,hl,hy.1],by linarith only [ht,hx,hr,hy.2]⟩
  obtain ⟨hm,h₁,h₂⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨hm,he _ h₁,he _ h₂⟩

theorem nearby_of_admitted (hu : Admitted V j z u) (hx : x ∈ around z (10*t))
    (ht : 20 * (t:ℝ) ≤ V.a * 2^j) : Nearby V j x u := by
  have he := around_mem.mp (around_symm.mp hx)
  push_cast at he
  exact move hu he (by linarith only [ht]) (by linarith only [ht])

private theorem shifted_hit (hu : u.1 ∈ ends (2*V.a) (V.A-V.a) j p)
    (hp : p ∈ u.2.toFinset.image Subtype.val) (hz : z ∈ around p t)
    (ht : (t:ℝ) ≤ V.a * 2^j) : visit V.a V.A j t z u = 1 := by
  obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hp
  have hd := around_mem.mp (around_symm.mp hz)
  unfold visit
  apply ite_eq_left
  exact ⟨move hu hd (by linarith only [ht]) (by linarith only [ht]),
    q,List.mem_toFinset.mp hq,he.symm ▸ mem_box_norm.mpr hd⟩

theorem centers_many (h : isolated V j s δ u v = 1) (ht : (t:ℝ) ≤ V.a * 2^j)
    (hR : t ≤ 2^j) (hd : t ≤ δ) (hs : 2*t ≤ s) (R : ℝ) :
    (box t).card ≤ ((centers V j).filter fun z => Detected V j t s δ R z u v).card := by
  unfold isolated crossing meeting at h
  split at h <;> [skip; contradiction]
  rename_i ha
  split at h <;> [skip; contradiction]
  split at h <;> [skip; contradiction]
  rename_i hn
  obtain ⟨p,hp⟩ := hn
  obtain ⟨hm,hb,h₁,h₂⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu,hv⟩ := Finset.mem_inter.mp hm
  rw [← around_card p]
  apply Finset.card_le_card
  intro z hz
  refine Finset.mem_filter.mpr ⟨centers_cover V hb hR hz,shifted_hit h₁ hu hz ht,
    shifted_hit h₂ hv hz ht,fun q hq he => ?_⟩
  have hq' : q ∈ common u v := Finset.mem_inter.mpr ⟨outer_mem hq.1,outer_mem hq.2⟩
  have hw : dist z p ≤ t := by rw [dist_eq_norm]; exact around_mem.mp hz
  rcases ha q hq' p hm with hl | hl
  · linarith only [dist_triangle q p z,hl,show dist p z ≤ t from (dist_comm p z).le.trans hw,
      Nat.cast_le (α := ℝ) |>.mpr hd]
  have hs' : 2*(t:ℝ) ≤ s := by exact_mod_cast hs
  linarith only [dist_triangle q z p,he,hw,hs',hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

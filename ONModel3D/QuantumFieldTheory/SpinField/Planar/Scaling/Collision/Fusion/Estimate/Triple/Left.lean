module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Result
import Mathlib.Tactic.Abel

/-! One remote ordinary leg in each first-copy reading of the exchange
in large-charge/gaussmark.md (6). The partner chosen in the exchange
changes the number of ordinary or double labels in the near region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple

open NonGaussian NearLeg.Label NearLeg.Mirror Bridge.Arm
open Dipole.Label (atSites doubles)

variable {ν : State} {x u v y z w : Site} {k s : ℕ}

/-- Before choosing the partner, the doubled centers are z and y,w.
The remote leg x is positive and the other ordinary legs are v and u. -/
private theorem initial_layout (h : Location {y,z,w,v} u x k s) (hn : [u,v,y,z,w].Nodup)
    (ha : ∀ a ∈ [y,w], ¬ zone s a u) : Layout h.domain [z] [y,w] [x,v] [u] := by
  have hz : z ∈ h.domain.centers := by change z ∈ ({y,z,w,v} : Set Site); simp
  have hv : v ∈ h.domain.centers := by change v ∈ ({y,z,w,v} : Set Site); simp
  have hyw (a) (hm : a ∈ [y,w]) : a ∈ h.domain.centers := by
    change a ∈ ({y,z,w,v} : Set Site)
    simp at hm ⊢
    exact hm.imp_right fun he => .inr (.inl he)
  have hx {a : Site} (hm : a ∈ h.domain.centers) : a ≠ x :=
    h.not_far (.inr ⟨a, hm, .inl rfl⟩)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨hyw, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or]
    grind
  · simpa using hz
  · intro a h₁ b h₂
    obtain rfl := List.mem_singleton.mp h₁
    rcases List.mem_cons.mp h₂ with rfl | h₂
    · exact fun hax => h.not_far (.inr ⟨_, hz, hax⟩) rfl
    obtain rfl := List.mem_singleton.mp h₂
    exact fun haz => hn.2.1.2.1 (h.domain.unique hv hz (h.domain.self _ hv) haz)
  · simp only [List.mem_singleton]
    grind
  · intro a h₁ b h₂
    obtain rfl := List.mem_singleton.mp h₂
    exact ha a h₁
  · intro a h₁
    have hax := hx (hyw a h₁)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ ⊢
    grind
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inl rfl
    obtain rfl := List.mem_singleton.mp hb
    exact h.domain.contains hv
  · intro b hb
    exact .inr (.inl (List.mem_singleton.mp hb))
  · have := h.distinct
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    grind

local macro "charge_identity" : tactic =>
  `(tactic| (simp only [first, word, value, atSites, doubles, labels_cons, labels_nil]
             congr 1
             apply Additive.ofMul.injective
             simp only [ofMul_div, ofMul_mul, ofMul_pow, ofMul_one]
             abel))

private theorem first_w (ν : State) (x u v y z w : Site) :
    first ν x u v y z w w = value ν [z] [y] [x,v] [w,u] := by charge_identity

private theorem first_y (ν : State) (x u v y z w : Site) :
    first ν x u v y z w y = value ν [z] [w] [x,v] [y,u] := by charge_identity

private theorem first_u (ν : State) (x u v y z w : Site) :
    first ν x u v y z w u = value ν [z] [y,w] [x,v] [] := by charge_identity

private theorem first_tip (ν : State) (x u v y z w t : Site) :
    first ν x u v y z w t = value ν [z] [y,w] [t,x,v] [u] := by charge_identity

/-- A uniform one-remote-leg constant controls all rows of the first column. -/
theorem left (hν : IsFreeBoundaryState betaChi ν) : Left ν := by
  obtain ⟨C, hC, hlevel⟩ := NearLeg.Label.uniform 3 4
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro x u v y z w k s W m _ hn ha h e
  have hl := initial_layout h hn ha
  have hb := hlevel hν e le_rfl
  have hx : fee ν s x W x = W / rate ν s := ite_eq_left rfl
  have hu : fee ν s x W u = rate ν s := ite_eq_right h.distinct
  have hv := e.base v (by change v ∈ ({y,z,w,v} : Set Site); simp)
  have hy : y ∈ h.domain.centers := by change y ∈ ({y,z,w,v} : Set Site); simp
  have hw := e.base w (by change w ∈ ({y,z,w,v} : Set Site); simp)
  have ht := e.near y hy _ ((h.choice 0) _ hy).1
  have hr := rate_pos hν s
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro t ht'
    rcases List.mem_cons.mp ht' with htw | hty
    · rw [htw, first_w]
      refine (hb _ _ _ _ (by norm_num) (by norm_num)
        (hl.flip.perm (List.Perm.swap w y [])).demote.flip (by norm_num)).trans_eq ?_
      simp only [cost, price_cons, price_nil, List.length_cons, List.length_nil, hx, hv,
        hw, hu, ← rate_sq hν]
      field_simp
      ring
    rw [List.mem_singleton.mp hty, first_y]
    refine (hb _ _ _ _ (by norm_num) (by norm_num) hl.flip.demote.flip (by norm_num)).trans_eq ?_
    simp only [cost, price_cons, price_nil, List.length_cons, List.length_nil, hx, hv,
      e.base y hy, hu, ← rate_sq hν]
    field_simp
    ring
  · rw [first_u]
    refine (hb _ _ _ _ (by norm_num) (by norm_num) (hl.remove (List.Perm.refl [u]))
      (by norm_num)).trans_eq ?_
    simp only [cost, price_cons, price_nil, List.length_cons, List.length_nil, hx, hv]
    field_simp
    ring
  · rw [first_tip]
    refine (hb _ _ _ _ (by norm_num) (by norm_num) (hl.receive (h.choice 0) List.mem_cons_self)
      (by norm_num)).trans_eq ?_
    simp only [cost, price_cons, price_nil, List.length_cons, List.length_nil,
      hx, ht, hv, hu, ← rate_sq hν]
    field_simp
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple
